/-
Copyright (c) 2025 Filippo A. E. Nuccio. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Filippo A. E. Nuccio, Michael Rothgang, Floris van Doorn
-/

module

public import Mathlib.Analysis.Distribution.TestFunction

/-!
# Additional lemmas about test functions -/

@[expose] public section

open Function Seminorm SeminormFamily Set TopologicalSpace UniformSpace
open scoped BoundedContinuousFunction NNReal Topology
open scoped BoundedContinuousFunction NNReal Topology ContDiff

variable {𝕜 𝕂 : Type*} [NontriviallyNormedField 𝕜] [RCLike 𝕂]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [NormedSpace 𝕂 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F'] [NormedSpace 𝕂 F']
  {n : ℕ∞}
  {n k : ℕ∞}

open Distributions

namespace TestFunction

theorem differentiable_withOrder (f : 𝓓^{n}(Ω, F)) (hn : 1 ≤ n) : Differentiable ℝ f :=
  f.contDiff.differentiable (by exact_mod_cast ENat.one_le_iff_ne_zero.mp hn)

theorem differentiable (f : 𝓓(Ω, F)) : Differentiable ℝ f :=
  f.contDiff.differentiable (by decide)

attribute [fun_prop] TestFunction.contDiff

/-- A lemma that is useful for fun_prop -/
@[fun_prop]
lemma contDiff_one {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : 𝓓(Ω, F)) : ContDiff ℝ 1 φ :=
  φ.contDiff.of_le (mod_cast le_top)

@[simp]
lemma eq_zero (f : 𝓓^{n}(Ω, F)) {x : E} (hx : x ∉ Ω) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport <| mt (f.tsupport_subset ·) hx

end TestFunction
