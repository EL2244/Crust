import Ml87.Glaze.Common.Tools.Mean
-- A copy of `Common.Smoothing.Statement` at the constants of ML-DSA-87.
/-! # The image of a wide Gaussian pair is nearly uniform, at ML-DSA-87

A matrix `A` has even cosets from two widths on if the normal densities of `(y₁, y₂)` sum to nearly the same mass over each coset of the kernel of `[A | I]`. Then
`A y₁ + y₂` is nearly uniform modulo `q` (`Implies`, the one claim of this file). Widths are standard deviations. One set of bad matrices serves all centres and all
larger widths, so these may depend on `A` and on secrets. The figures of the source are not copied. The one pair of widths at this set is that of
`JointTest.GoodMatrices`: `√32 · 941` and 941, with the error `2⁻¹¹⁰`, for all but `2⁻²⁹⁰` of the matrices. It is a concrete form of the regularity theorem of
Lyubashevsky, Peikert and Regev (Eurocrypt 2013, section 7). The error is a ratio of masses, and as a distance it would cost `2⁻³⁸` over `2⁷²` uses.
`JointTest/Witness/Smoothing` shows that no matrix has even cosets at 874 in place of 941, and that the zero matrix fails at 941.

Shares are over all matrices. A fixed ExpandA reaches only `2^256` of them, so a design needs ExpandA as a random oracle and a seed that no party steers. At
this set that step is shown in `Game/Statement/Seeded`, for a trusted dealer, one key and a classical adversary that starts after the deal, and in
`Game/Statement/Generated`, where the seed comes from the parties' coins and a choice among `R` deals costs the factor `R`. No claim prices a seed that a party
picks by itself. With a share `2^-a`, a union bound gives `K 2^-a` for `K` keys or tried seeds, and at most `2⁻³⁴` for all `2^256` seeds at `a = 290`. No test of a given
matrix is offered.

The definitions cover ideal Gaussians with independent coefficients, and the image alone. A sampler with a table or a cut tail, a nonce that is
conditioned on a response, and a sum of several parties' Gaussians each need a further step. -/
noncomputable section
namespace Common.Smoothing
open Real
open scoped ENNReal

/-- The normal density of standard deviation `σ`. -/
def density (σ t : ℝ) : ℝ := exp (-t ^ 2 / (2 * σ ^ 2)) / (σ * √(2 * π))
open Classical in
/-- The sum of the normal densities with widths `w` and centres `u` over the integer pairs whose image is `t`. -/
def cosetMass (A : Mat) (w u : Vec 7 ℝ × Vec 8 ℝ) (t : Vec 8 Fq) : ℝ := ∑' y : Pair,
  if image A y = t then (∏ i, density (w.1 i) (y.1 i - u.1 i)) * ∏ i, density (w.2 i) (y.2 i - u.2 i) else 0
/-- For all widths from `σ₁` on in the first part and from `σ₂` on in the second, and for all real centres, each coset has the
mass `q^-2048` within a relative error `ε`. -/
def Even (ε σ₁ σ₂ : ℝ) (A : Mat) : Prop := ∀ w u : Vec 7 ℝ × Vec 8 ℝ, (∀ i, σ₁ ≤ w.1 i) → (∀ i, σ₂ ≤ w.2 i) →
  ∀ t, |(q : ℝ) ^ 2048 * cosetMass A w u t - 1| ≤ ε
/-- For the same widths and centres, the image of a discrete Gaussian pair is within a ratio of `(1 + ε)/(1 - ε)` of
uniform, both ways. -/
def Smooths (ε σ₁ σ₂ : ℝ) (A : Mat) : Prop :=
  ∀ (w u : Vec 7 ℝ × Vec 8 ℝ), (∀ i, σ₁ ≤ w.1 i) → (∀ i, σ₂ ≤ w.2 i) →
    let p := (indep₂ (fun i => gauss (w.1 i) (u.1 i)) fun i => gauss (w.2 i) (u.2 i)).map (image A)
    RatioLe (.ofReal ((1 + ε) / (1 - ε))) p (unif _) ∧ RatioLe (.ofReal ((1 + ε) / (1 - ε))) (unif _) p
/-- Even cosets give a nearly uniform image. -/
def Implies : Prop := ∀ (ε σ₁ σ₂ : ℝ) (A : Mat), 0 < σ₁ → 0 < σ₂ → ε < 1 → Even ε σ₁ σ₂ A → Smooths ε σ₁ σ₂ A
/-- All but a share `2^-a` of the matrices have even cosets from the widths `σ₁` and `σ₂` on, with error `2^-b`. The widths come first here, and the error comes first in `Even`. -/
def Mostly (σ₁ σ₂ : ℝ) (a b : ℕ) : Prop := mean (unif Mat) (fun A => ind ¬ Even (1 / 2 ^ b) σ₁ σ₂ A) ≤ 1 / 2 ^ a

end Common.Smoothing
