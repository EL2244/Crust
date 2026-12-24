import LowerBounds.Reject.Gauss.Statement
/-! # A public offset and a narrow Gaussian term

A shown coefficient is a public offset `a` plus a secret term `z = y + c u`, where `y` is Gaussian and `u` is the key. An
attempt passes only if each coefficient of `a + z` stays inside a window. A wide `y` crosses the edge of the window, and a narrow
one hides the key badly. So a proof that simulates the shown term with no key pays in attempts at every width.

The model is that of `LowerBounds.Reject.Gauss` with one party: real Gaussian values, a Gaussian key, and public data that are
independent of both. The offsets are independent of `y` and `u` given the data. The simulation is statistical and covers the
data and `z`, and it need not reproduce the offsets. A plain reduction does not imply it. For the low part of an opened
commitment the model is a heuristic, since that part is a function of the secret terms.

The bound here adds a tail term where Theorem 6 of `proofs/lower-bounds/plain-nonce.md` uses concentration for truncated normals, so its figures are
weaker: 350 attempts where that theorem gives 2,100. No figure is proved for a choice among many candidates. -/
noncomputable section
namespace LowerBounds.Nonce.Offset
open MeasureTheory ProbabilityTheory Real Common LowerBounds.Reject.Gauss
open scoped ENNReal NNReal

/-- The offsets. `dist d` is their distribution given the data, `base r` is a distribution of one coefficient on polynomial `r`
with which it is compared, and `window r` is the bound on a shown coefficient. -/
structure Offsets (R n : ℕ) (D : Type) where
  dist : D → Measure (Reject.Gauss.Vec R n)
  base : Fin R → Measure ℝ
  window : Fin R → ℝ

variable {R n : ℕ} {D : Type} (X : Offsets R n D) (M : Model 1 R n D)

/-- The chance over the offsets that `a + z` lies inside the window. -/
def Offsets.lands (d : D) (z : Reject.Gauss.Vec R n) : ℝ≥0∞ := X.dist d {a | ∀ i, |a i + z i| < X.window i.1}
/-- An attempt passes only inside the window. Any further test, secret or public, may reject. -/
def Offsets.Inside : Prop := ∀ d x, ENNReal.ofReal (M.acc d x) ≤ X.lands d ((x 0).2 + M.mul d (x 0).1)
/-- The offsets have a density of at most `K` against independent draws from `base`, as for a public choice among `K` candidates. -/
def Offsets.Spread (K : ℝ≥0∞) : Prop :=
  (∀ d, IsProbabilityMeasure (X.dist d)) ∧ (∀ r, IsProbabilityMeasure (X.base r)) ∧
    ∀ g : Reject.Gauss.Vec R n → ℝ≥0∞, Measurable g →
      mean M.data (fun d => ∫⁻ a, g a ∂X.dist d) ≤ K * ∫⁻ a, g a ∂Measure.pi fun i => X.base i.1
/-- The mean over `base` of the `m`-th power of the chance that one coefficient of `a + y` lies inside the window. -/
def Offsets.share (r : Fin R) (m : ℕ) : ℝ≥0∞ :=
  ∫⁻ a, gaussianReal 0 (M.pieceVar 0 r) {y | |a + y| < X.window r} ^ m ∂X.base r

/-- **Offset and narrow term.** Let the simulation err by at most `ε` for each pass. Take a cut `χ > 0` with `gain ε χ < 1`, a
radius `ρ`, and `t ≤ χ`, `s` with `t ≤ s ρ`. The factor `e^(-t ρ)` is the price of hiding a shift of length `ρ`, in widths of `y`. The
first term is the price of the window, and the second bounds the chance that the shift looks shorter than `ρ`. -/
def OffsetBound : Prop :=
  ∀ (R n : ℕ) (D : Type) (M : Model 1 R n D) (X : Offsets R n D) (K : ℝ≥0∞) (τ ε χ t ρ s : ℝ) (m : ℕ),
    M.TestOk → M.PiecesOk → 0 < τ → M.ChallengesOk τ → X.Inside M → X.Spread M K → 0 < ε → M.KeyFreeChecked ε →
    0 < χ → gain ε χ < 1 → 0 ≤ t → t ≤ χ → 0 ≤ ρ → 0 ≤ s → t ≤ s * ρ → 1 ≤ m →
    M.passHonest ≤ ENNReal.ofReal (exp (-(t * ρ)) / (1 - gain ε χ) ^ 2) *
      ((K * ∏ r, X.share M r m ^ n) ^ (1 / m : ℝ) + ENNReal.ofReal (exp (s * ρ ^ 2) *
        ∏ r, (1 + 2 * (M.spread 0 r ^ 2 / M.pieceVar 0 r) * τ ^ 2 * s) ^ (-(n / (2 * τ)) : ℝ)))

/-- **A Gaussian model of ML-DSA-65's second block.** The standard's uniform key is not covered. Six polynomials, challenges
of weight 49, a Gaussian key of the stock variance 20/3, offsets
uniform on the cell `[-γ₂, γ₂]` with no choice, the window `γ₂ - β` and an error of `2^(-64)`. At every width `σ` of the term, an
attempt passes with chance at most 1/350. -/
def SecondBlock : Prop :=
  ∀ (D : Type) (M : Model 1 6 256 D) (X : Offsets 6 256 D) (σ : ℝ), M.TestOk → M.PiecesOk → M.ChallengesOk 49 →
    (∀ r, M.width r = σ ∧ M.share 0 r = 1 ∧ M.spread 0 r ^ 2 = 20 / 3 ∧
      X.base r = volume[|Set.Icc (-261888) 261888] ∧ X.window r = 261888 - 196) →
    X.Inside M → X.Spread M 1 → M.KeyFreeChecked (1 / 2 ^ 64) → M.passHonest ≤ 1 / 350

end LowerBounds.Nonce.Offset
