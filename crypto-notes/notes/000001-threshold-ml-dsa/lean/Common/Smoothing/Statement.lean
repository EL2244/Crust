import Common.Tools.Mean
/-! # The image of a wide Gaussian pair is nearly uniform

For most matrices `A`, the vector `A y₁ + y₂` is nearly uniform modulo `q` once the Gaussian parts `y₁` and `y₂` are wider
than the smoothing parameter of the kernel of `[A | I]`. This is a concrete form of the regularity theorem of Lyubashevsky,
Peikert and Regev (Eurocrypt 2013, section 7), with two widths, all centres and a computed bound. Widths are standard
deviations. One set of bad matrices serves all centres and all larger widths, so these may depend on `A` and on secrets.

Shares are over all matrices. A fixed ExpandA reaches only `2^256` of them, so a design needs ExpandA as a random oracle
(`Ladder.EmbedMatrix`) and a seed that no party steers. With a share `2^-a`, `K` keys cost `K 2^-a`, a party that tries `Q` seeds
gains `Q 2^-a`, and a quantum search gains about `Q^2 2^-a`. No test of a given matrix is offered.

The claims cover ideal Gaussians with independent coefficients, and the image alone. A sampler with a table or a cut
tail, a nonce that is conditioned on a response, and a sum of several parties' Gaussians each need a further step. -/
noncomputable section
namespace Common.Smoothing
open Real
open scoped ENNReal

/-- The normal density of standard deviation `σ`. -/
def density (σ t : ℝ) : ℝ := exp (-t ^ 2 / (2 * σ ^ 2)) / (σ * √(2 * π))
open Classical in
/-- The sum of the normal densities with widths `w` and centres `u` over the integer pairs whose image is `t`. -/
def cosetMass (A : Mat) (w u : Vec 5 ℝ × Vec 6 ℝ) (t : Vec 6 Fq) : ℝ := ∑' y : Pair,
  if image A y = t then (∏ i, density (w.1 i) (y.1 i - u.1 i)) * ∏ i, density (w.2 i) (y.2 i - u.2 i) else 0
/-- For all widths from `σ₁` on in the first part and from `σ₂` on in the second, and for all real centres, each coset has the
mass `q^-1536` within a relative error `ε`. -/
def Even (ε σ₁ σ₂ : ℝ) (A : Mat) : Prop := ∀ w u : Vec 5 ℝ × Vec 6 ℝ, (∀ i, σ₁ ≤ w.1 i) → (∀ i, σ₂ ≤ w.2 i) →
  ∀ t, |(q : ℝ) ^ 1536 * cosetMass A w u t - 1| ≤ ε
/-- For the same widths and centres, the image of a discrete Gaussian pair is within a ratio of `(1 + ε)/(1 - ε)` of
uniform, both ways. -/
def Smooths (ε σ₁ σ₂ : ℝ) (A : Mat) : Prop :=
  ∀ (w u : Vec 5 ℝ × Vec 6 ℝ), (∀ i, σ₁ ≤ w.1 i) → (∀ i, σ₂ ≤ w.2 i) →
    let p := (indep₂ (fun i => gauss (w.1 i) (u.1 i)) fun i => gauss (w.2 i) (u.2 i)).map (image A)
    RatioLe (.ofReal ((1 + ε) / (1 - ε))) p (unif _) ∧ RatioLe (.ofReal ((1 + ε) / (1 - ε))) (unif _) p
/-- Even cosets give a nearly uniform image. -/
def Implies : Prop := ∀ (ε σ₁ σ₂ : ℝ) (A : Mat), 0 < σ₁ → 0 < σ₂ → ε < 1 → Even ε σ₁ σ₂ A → Smooths ε σ₁ σ₂ A
/-- All but a share `2^-a` of the matrices have even cosets from the widths `σ₁` and `σ₂` on, with error `2^-b`. -/
def Mostly (σ₁ σ₂ : ℝ) (a b : ℕ) : Prop := mean (unif Mat) (fun A => ind ¬ Even (1 / 2 ^ b) σ₁ σ₂ A) ≤ 1 / 2 ^ a

/-- Seven pairs of widths that suffice, each with error `2^-240` for all but `2^-200` of the matrices. They form a staircase,
and a pair between two steps needs a certificate of its own. The last line splits the same 440 bits another way. -/
def Figures : Prop :=
  (∀ σ ∈ [(11000, 950), (7970, 1240), (5000, 1830), (4000, 2210), (2900, 2900), (2000, 4000), ((1000, 7000) : ℝ × ℝ)],
    Mostly σ.1 σ.2 200 240) ∧ Mostly 2900 2900 300 140
/-- Six further pairs, which designs use as floors. The first two are the floors of Moulin's dither. The last line is
Graupel's, with the variances `0.9 a²/230` for `a = 123000` and `a = 20800`. -/
def Used : Prop :=
  (∀ σ ∈ [(9182, 1193), (9716, 1050), (7127, 1391), (6720, 1442), ((4245, 2963) : ℝ × ℝ)],
    Mostly σ.1 σ.2 200 240) ∧
  Mostly √(123000 ^ 2 * (9 / 10) / 230) √(20800 ^ 2 * (9 / 10) / 230) 200 240
/-- A control on the widths. At about 0.82 times three of the seven pairs no matrix passes, even at the ratio 3, since the
value 0 is too likely. So these pairs lie within a factor of about 1.22 of what is necessary. -/
def Narrow : Prop := ∀ σ ∈ [(9000, 780), (2380, 2380), ((820, 5750) : ℝ × ℝ)], ∀ A, ¬ Smooths (1 / 2) σ.1 σ.2 A
/-- A control on the matrix. The zero matrix fails at the largest widths of all seven pairs, so the bad set is not empty. -/
def ZeroFails : Prop := ¬ Smooths (1 / 2) 11000 7000 0
end Common.Smoothing
