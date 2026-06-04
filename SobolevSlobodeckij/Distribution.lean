/-
Copyright (c) 2025 Filippo A. E. Nuccio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Filippo A. E. Nuccio, Michael Rothgang, Floris van Doorn
-/

module

public import Mathlib.Analysis.Distribution.Distribution

/-!
# Additions to `Distribution.Distribution

-/
@[expose] public section

open Set TopologicalSpace
open scoped Distributions CompactConvergenceCLM

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
  {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  {F' : Type*} [AddCommGroup F'] [Module ℝ F'] [TopologicalSpace F']
  {n k : ℕ∞}



variable [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
variable [IsTopologicalAddGroup F'] [ContinuousSMul ℝ F']

namespace Distribution

section ofFun


variable [MeasurableSpace E] [OpensMeasurableSpace E]

open Function Seminorm SeminormFamily Set TopologicalSpace MeasureTheory
open scoped BoundedContinuousFunction NNReal Topology ContDiff Distributions

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (Ω n) in
/-- The distribution of given order induced by a function:
0 if that function is not locally integrable. -/
noncomputable def ofFunWithOrder (f : E → F) (μ : Measure E := by volume_tac) :
    𝓓'^{n}(Ω, F) :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.lsmul ℝ ℝ) μ f

variable (Ω) in
/-- The smooth distribution induced by a function: 0 if that function is not locally integrable. -/
noncomputable def ofFun (f : E → F) (μ : Measure E := by volume_tac) : 𝓓'(Ω, F) :=
  ofFunWithOrder Ω ⊤ f μ

-- TODO: be more consistent about the naming: which is φ and which is f ?

@[simp]
lemma ofFunWithOrder_apply {f : E → F} {μ : Measure E} (hf : LocallyIntegrableOn f Ω μ)
    {φ : 𝓓^{n}(Ω, ℝ)} :
    ofFunWithOrder Ω n f μ φ = ∫ x, φ x • f x ∂μ := by
  simp [ofFunWithOrder, TestFunction.integralAgainstBilinCLM, hf]
  sorry -- adaptation note: proof was done now

@[simp]
lemma ofFun_apply {f : E → F} {μ : Measure E} (hf : LocallyIntegrableOn f Ω μ)
    {φ : 𝓓(Ω, ℝ)} :
    ofFun Ω f μ φ = ∫ x, φ x • f x ∂μ :=
  ofFunWithOrder_apply hf

lemma ofFunWithOrder_of_not_locallyIntegrable {f : E → F} {μ : Measure E}
    (hf : ¬LocallyIntegrableOn f Ω μ) : ofFunWithOrder Ω n f μ = 0 := by
  ext φ
  simp_rw [ofFunWithOrder, TestFunction.integralAgainstBilinCLM, hf]
  dsimp
  rfl -- TODO: this line used to be not necessary!

-- rename: ofFun_of_not_locallyIntegrableOn
lemma ofFun_of_not_locallyIntegrable {f : E → F} {μ : Measure E} (hf : ¬LocallyIntegrableOn f Ω μ) :
    ofFun Ω f μ = 0 := by
  ext φ
  simp [ofFun, ofFunWithOrder_of_not_locallyIntegrable hf]

lemma ofFunWithOrder_ae_congr {f f' : E → F} {μ : Measure E} (h : f =ᵐ[μ.restrict Ω] f') :
  ofFunWithOrder Ω n f μ = ofFunWithOrder Ω n f' μ := sorry

lemma ofFun_ae_congr {f f' : E → F} {μ : Measure E} (h : f =ᵐ[μ.restrict Ω] f') :
    ofFun Ω f μ = ofFun Ω f' μ := ofFunWithOrder_ae_congr h

@[simp]
lemma ofFunWithOrder_zero {μ : Measure E} : ofFunWithOrder Ω n (0 : E → F) μ = 0 := by
  ext φ
  simp [ofFunWithOrder, TestFunction.integralAgainstBilinCLM]
  rfl -- TODO: this line used to be not necessary!

@[simp]
lemma ofFun_zero {μ : Measure E} : ofFun Ω (0 : E → F) μ = 0 := by
  ext φ
  simp [ofFun]

-- move
lemma _root_.TestFunction.integrable_smul {f : E → F} {μ : Measure E} (φ : 𝓓(Ω, ℝ))
    (hf : LocallyIntegrableOn f Ω μ) :
    Integrable (fun x ↦ φ x • f x) μ :=
  φ.integrable_bilin (ContinuousLinearMap.lsmul ℝ ℝ) hf

@[simp]
lemma ofFun_add {f g : E → F} {μ : Measure E}
    (hf : LocallyIntegrableOn f Ω μ) (hg : LocallyIntegrableOn g Ω μ) :
    ofFun Ω (f + g) μ = ofFun Ω f μ + ofFun Ω g μ := by
  ext φ
  sorry /- proof was
  rw [ContinuousLinearMap.add_apply, ofFun_apply hf, ofFun_apply hg, ofFun_apply (hf.add hg),
    ← integral_add (φ.integrable_smul hf) (φ.integrable_smul hg)]
  simp -/

lemma ofFun_neg {f : E → F} {μ : Measure E} : ofFun Ω (-f) μ = -ofFun Ω f μ := by
  ext φ
  by_cases hf: LocallyIntegrableOn f Ω μ
  · simp [ofFun_apply hf, ofFun_apply hf.neg, integral_neg]
  · have : ¬ LocallyIntegrableOn (-f) Ω μ := by rwa [locallyIntegrableOn_neg_iff]
    simp [*, ofFun_of_not_locallyIntegrable]

@[simp]
lemma ofFun_smul {f : E → F} {μ : Measure E} (c : ℝ) : ofFun Ω (c • f) μ = c • ofFun Ω f μ := by
  by_cases! hc : c = 0
  · simp [hc]
  by_cases hf: LocallyIntegrableOn f Ω μ; swap
  · have : ¬ LocallyIntegrableOn (c • f) Ω μ := by simp [hc, hf]
    simp [ofFun_of_not_locallyIntegrable this, ofFun_of_not_locallyIntegrable hf]
  ext φ
  rw [ofFun_apply (hf.smul c)]
  simp only [Pi.smul_apply]
  sorry /- proof was
  rw [ContinuousLinearMap.coe_smul']
  dsimp -- TODO: this used to be not necessary!
  rw [ofFun_apply hf, ← integral_smul c]
  congr with x
  module -/

lemma ofFun_inj {f f' : E → F} {μ : Measure E} (h : ofFun Ω f μ = ofFun Ω f' μ) :
    f =ᵐ[μ.restrict Ω] f' := by
  sorry

end ofFun

-- Everything below is quite experimental, although mathematically correct

section fderiv

variable [FiniteDimensional ℝ E]

-- NOTE: these definitions will change (but not their type).
-- Essentially, using the fact that `E` is finite dimensional, you can put the `v : E`
-- argument wherever you want and keep continuity

-- TODO: where to put the minus ? Doesn't matter mathematically of course
noncomputable def fderivCLM :
    𝓓'(Ω, F) →L[ℝ] 𝓓'(Ω, E →L[ℝ] F) where
  toFun T :=
  { toFun f :=
    { toFun v := lineDerivCLM v T f
      map_add' := sorry
      map_smul' := sorry
      cont := have : FiniteDimensional ℝ E := inferInstance; sorry }
    map_add' := sorry
    map_smul' := sorry
    cont := sorry }
  map_add' := sorry
  map_smul' := sorry
  cont := sorry

end fderiv

section iteratedFDeriv

--
open Distribution ContinuousMultilinearMap
--
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
-- variable [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
--
noncomputable def iteratedFDerivCLM (i : ℕ) :
    𝓓'(Ω, F) →L[ℝ] 𝓓'(Ω, E [×i]→L[ℝ] F) :=
  sorry -- fails to find a `Module ℝ (ContinuousMultilinearMap ℝ (fun i ↦ E) F)` instance; was
  -- Nat.recOn i
  --   (mapCLM (continuousMultilinearCurryFin0 ℝ E F).symm)
  --   fun j rec ↦
  --     letI C : (E →L[ℝ] E [×j]→L[ℝ] F) →L[ℝ] (E [×(j+1)]→L[ℝ] F) :=
  --       (continuousMultilinearCurryLeftEquiv ℝ (fun (_ : Fin j.succ) ↦ E) F).symm
  --     (mapCLM C) ∘L fderivCLM ∘L rec
--
-- TODO: write lemmas for this...
--
end iteratedFDeriv

end Distribution
