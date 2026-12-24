import LowerBounds.Reject.Gauss.Statement
/-! # Narrow periodic patterns along hidden directions save little

A signer's response, divided by the deviations of its nonce piece, is standard normal in `d` dimensions and shifted by `B`
along a unit vector `v`, since the stock verifier fixes `z = y + c s`. A local test keeps it with a chance `keep z` in
`[0, 1]`. If the test passes once in `M` attempts, the accepted response has the density `M · keep z` times that of the
shifted normal. A key-free proof aims at the centred normal,
and the *plain cut* is the best test for that aim. Here the proof may aim at the centred normal times a periodic *pattern*,
or at a mixture of such targets, in the hope that a problem on hidden directions hides the pattern.

* `Smoothed`: if the target, averaged over normal noise of width `s` round any centre, stays above `f`, the error is at least `f`
  times the deficit of the cut at the shift `B √(1 - s²)` and the factor `M / f`.
* `PatternMean`: such an average of a pattern lies within its spread of 1.
* `Mixtures` (Theorem 2 of proofs/lower-bounds/hidden-directions.md): so `M ≥ f · cut (B √(1 - s²)) (ε / f)` with `f = (1 - δ_s) / (1 + δ_1)`.
* `Orthogonal`: the spread of orthogonal directions with periods at most `ℓ`.
* `Attempts17`: at `B ≥ 0.0836` and `ε = 2^-64`, with periods up to 0.1 along up to 2,816 orthogonal directions,
  `M^17 ≥ 60,000`.

All densities are taken against the standard normal, which leaves the Hellinger error as it is. The claims hold for every
`M`, so also where `1 / M` is the pass rate. Pattern, phase and lattice may depend on the key and the challenge, since the
claims hold for each of them.

The bound fades as periods grow. At `B = 0.0836` and `2^-64`, `Mixtures` with `Orthogonal` gives for `M^17`, with one
direction and with 2,816 orthogonal ones, at least 81,000 and 79,100 at period 0.1, 67,100 and 53,900 at 0.3, and 13,700 and 596 at 1 (computed in
`code/calc/bounds/hidden-directions.py`), with nothing from about 2.6 and 1.3 on. A pattern of
period 16 escapes (`Witness/Wide.lean`). The margin over 60,000 is thin: the plain cut itself falls under it at `B = 0.0812`,
or at the error `2^-61` (computed).

What lies outside: tests that read other parties' states, shifts of several lengths, an error that holds only on average
over keys and challenges, targets whose normal factor is narrower than the piece, and integers. The shift 0.0836 is an
estimate of the root mean square for the shortest hard key part, with 16 of 17 signers corrupt, an opened commitment (`d = 2816`) and the widths
124,000 and 24,500. The error `2^-64` is one part in `2^64` signatures, and at `2^-40` the plain cut takes about 3,100 attempts
(computed). No claim speaks of hardness. Ways out are wide periods, a piece shaped along the key part, and targets that
thin the tail, such as matched moments. -/
noncomputable section
namespace LowerBounds.Reject.Hidden
open MeasureTheory ProbabilityTheory Real
open Gauss (hell)
open scoped ENNReal RealInnerProductSpace

/-- The space of responses. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The standard normal distribution. -/
abbrev normal (d : ℕ) : Measure (Space d) := stdGaussian (Space d)

/-- The density of a standard normal shifted by `B`, against the centred one, at the projection `x`. -/
def tilt (B x : ℝ) : ℝ := exp (B * x - B ^ 2 / 2)

/-- The deficit of the cut: the squared Hellinger distance from the centred normal down to `M` times the shifted one, counted
where the second lies below the first. -/
def deficit (B M : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (if M * tilt B x < 1 then hell 1 (M * tilt B x) else 0) ∂gaussianReal 0 1

/-- The factor of the plain cut: the least `M` whose deficit is at most `ε`. -/
def cut (B ε : ℝ) : ℝ := sInf {M | 0 ≤ M ∧ deficit B M ≤ ENNReal.ofReal ε}

variable {d : ℕ}

/-- A local test on a response with a shift along the unit vector `v`. -/
structure Test (d : ℕ) where
  v : Space d
  unit : ‖v‖ = 1
  keep : Space d → ℝ
  measurable : Measurable keep
  chance : ∀ z, 0 ≤ keep z ∧ keep z ≤ 1

/-- The squared Hellinger distance between the accepted response, at the shift `B` and the factor `M`, and the target `G`. -/
def Test.error (t : Test d) (B M : ℝ) (G : Space d → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (hell (M * t.keep z * tilt B ⟪t.v, z⟫) (G z).toReal) ∂normal d

/-- The mean of `G` under a normal distribution of width `s` round the centre `c`. -/
def blur (G : Space d → ℝ≥0∞) (s : ℝ) (c : Space d) : ℝ≥0∞ := ∫⁻ n, G (c + s • n) ∂normal d

/-- A pattern: a function of the inner products with `m` vectors, of period 1 in each and of mean 1 over the unit cube. The
vectors stand for a basis of the dual lattice. Independence is not asked, and the claims bind through the spread.
For independent vectors, a pattern is periodic under a lattice of rank `m`, constant along the orthogonal
complement of its span, and of mean 1 over a cell, and each such function has this form. -/
structure Pattern (d : ℕ) where
  m : ℕ
  dual : Fin m → Space d
  shape : (Fin m → ℝ) → ℝ≥0∞
  measurable : Measurable shape
  periodic : ∀ (x : Fin m → ℝ) (n : Fin m → ℤ), shape (x + fun j => (n j : ℝ)) = shape x
  mean_one : ∫⁻ x in {x | ∀ j, x j ∈ Set.Ioc 0 1}, shape x = 1

namespace Pattern
variable (P : Pattern d)
/-- The value of the pattern at a response. -/
def val (z : Space d) : ℝ≥0∞ := P.shape fun j => ⟪P.dual j, z⟫
/-- The sum of `exp(-2π² s² ‖k‖²)` over the nonzero points `k` of the dual lattice. -/
def spread (s : ℝ) : ℝ≥0∞ :=
  ∑' n : {n : Fin P.m → ℤ // n ≠ 0}, ENNReal.ofReal (exp (-2 * π ^ 2 * s ^ 2 * ‖∑ j, (n.1 j : ℝ) • P.dual j‖ ^ 2))
/-- The directions are orthogonal, with periods at most `ℓ`. -/
def Narrow (ℓ : ℝ) : Prop := (∀ i j, i ≠ j → ⟪P.dual i, P.dual j⟫ = 0) ∧ ∀ j, 1 / ℓ ≤ ‖P.dual j‖
end Pattern

/-- The mixture, under `μ`, of the centred normal times each pattern, normalised. -/
def mix {I : Type} [MeasurableSpace I] (μ : Measure I) (P : I → Pattern d) (z : Space d) : ℝ≥0∞ :=
  ∫⁻ i, (P i).val z / blur (P i).val 1 0 ∂μ

/-- **A target that survives noise pays nearly the cut.** -/
def Smoothed : Prop :=
  ∀ (d : ℕ) (t : Test d) (B M s f : ℝ) (G : Space d → ℝ≥0∞), 0 < M → 0 < s → s < 1 → 0 < f → Measurable G →
    ∫⁻ z, G z ∂normal d ≠ ⊤ → (∀ c, ENNReal.ofReal f ≤ blur G s c) →
    ENNReal.ofReal f * deficit (B * √(1 - s ^ 2)) (M / f) ≤ t.error B M G

/-- **Noise flattens a pattern.** -/
def PatternMean : Prop :=
  ∀ (d : ℕ) (P : Pattern d) (s δ : ℝ) (c : Space d), 0 ≤ δ → δ ≤ 1 → P.spread s ≤ ENNReal.ofReal δ →
    ENNReal.ofReal (1 - δ) ≤ blur P.val s c ∧ blur P.val s c ≤ ENNReal.ofReal (1 + δ)

/-- **Mixtures of patterns, in any number of directions.** Let `δ` bound the spreads at width `s` and `δ₁` those at width 1. -/
def Mixtures : Prop :=
  ∀ (d : ℕ) (t : Test d) (I : Type) [MeasurableSpace I] (μ : Measure I) [IsProbabilityMeasure μ] (P : I → Pattern d)
    (B M s δ δ₁ ε : ℝ), Measurable (fun p : I × Space d => (P p.1).val p.2) → 0 < M → 0 < s → s < 1 →
    0 ≤ δ → δ < 1 → 0 ≤ δ₁ → δ₁ < 1 → (∀ i, (P i).spread s ≤ ENNReal.ofReal δ ∧ (P i).spread 1 ≤ ENNReal.ofReal δ₁) →
    t.error B M (mix μ P) ≤ ENNReal.ofReal ε →
    let f := (1 - δ) / (1 + δ₁)
    f * cut (B * √(1 - s ^ 2)) (ε / f) ≤ M

/-- **Orthogonal directions.** -/
def Orthogonal : Prop :=
  ∀ (d : ℕ) (P : Pattern d) (ℓ s : ℝ), 0 < ℓ → P.Narrow ℓ →
    1 + P.spread s ≤ (∑' k : ℤ, ENNReal.ofReal (exp (-2 * π ^ 2 * k ^ 2 * s ^ 2 / ℓ ^ 2))) ^ P.m

/-- **Seventeen signers** with equal pieces and independent tests, each at a shift of at least 0.0836, still need 60,000
attempts. The claim is on the factor `M` of one test, and `M^17` is the count for all. -/
def Attempts17 : Prop :=
  ∀ (d : ℕ) (t : Test d) (I : Type) [MeasurableSpace I] (μ : Measure I) [IsProbabilityMeasure μ] (P : I → Pattern d)
    (B M : ℝ), 0.0836 ≤ B → Measurable (fun p : I × Space d => (P p.1).val p.2) → 0 < M →
    (∀ i, (P i).m ≤ 2816 ∧ (P i).Narrow 0.1) → t.error B M (mix μ P) ≤ ENNReal.ofReal (1 / 2 ^ 64) →
    60000 ≤ M ^ 17

end LowerBounds.Reject.Hidden
