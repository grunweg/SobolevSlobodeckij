# Sobolev-Slobodeckij spaces

This repository aims to formalise Sobolev-Slobodeckij spaces and their basic properties, at a level of [Mathlib standards](https://leanprover-community.github.io/contribute/values.html).

This is a continuation of the [mathlib](https://github.com/leanprover-community/mathlib4) branch at [PR 32305](https://github.com/leanprover-community/mathlib4/pull/32305). All of this material should eventually be merged into mathlib.

This repository already contains:
- basic definitions (weak derivatives, predicate `MemSobolev`, Sobolev space)
- Sobolev norm; `MemSobolev` iff finite Sobolev norm
- monotonicity in `k` and (if `Ω` is bounded) in `p`
- relation between Lebesgue and Sobolev spaces, inclusion of `W^{k+1,p}` into `W^{k,p}`
- `C^k` functions are Sobolev

In progress or planned:
- completeness, separability, uniform convexity
- smooth functions are dense
- deduce the Sobolev embedding theorem (using the Sobolev inequality which is already in mathlib)

This is joint work of Floris van Doorn, Filippo Nuccio and Michael Rothgang.

Related work: Moritz Doll's work on Bessel potential spaces (Fourier theory based Sobolev spaces): [mathlib branch](https://github.com/leanprover-community/mathlib4/pull/33329)

**Contributions** This repository is not open to external contributions by default. If you would like to coordinate (because you're working on something similar), do contact us by email (rothgang AT math dot uni dash bonn dot de) or on [Zulip](https://leanprover.zulipchat.com/).