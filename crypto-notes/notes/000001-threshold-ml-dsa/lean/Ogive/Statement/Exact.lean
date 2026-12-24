import Ogive.Statement.Row
/-! # Exact laws, the weight of an attempt, and what is asked of the samplers

The count of a group in real numbers (section 2 of proofs/glaze-committees.md, on the grid of scores of a row), the ideal number E°, the weight wt, and the
premise that the samplers lie near their exact laws. -/
noncomputable section
namespace Ogive
open Classical Finset Function Common Real MeasureTheory ProbabilityTheory
open scoped ENNReal
open Rime (Challenge)
open Rime.Constants (wide Good ec)
open AllLive (wt shift Filter)
open RimeCapped (sure normaliser)

/-- The dither on a grid of 2^g steps in ln 2, at the point U of [0, 1]. -/
def dither (g : ℕ) (U : ℝ) : ℝ := 2 ^ g * (log (1 + U * (2 ^ (1 / 2 ^ g : ℝ) - 1)) / log 2)
/-- The law of ⌊m - σ ξ + dither⌋, for a standard normal ξ and a uniform point of the dither. -/
def rounded (g : ℕ) (m σ : ℝ) : PMF ℤ :=
  let μ : Measure (ℝ × unitInterval) := (gaussianReal 0 1).prod volume
  have : IsProbabilityMeasure (μ.map fun x => ⌊m - σ * x.1 + dither g x.2⌋) :=
    (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable (by unfold dither; fun_prop))).2 inferInstance
  (μ.map fun x => ⌊m - σ * x.1 + dither g x.2⌋).toPMF
/-- The chance of an event. -/
def chance {β : Type} (p : PMF β) (E : β → Prop) : ℝ := (p.toOuterMeasure {x | E x}).toReal

namespace Row
variable (ρ : Row)
/-- The step u₁ of the grid of scores, its ratio ϱ, the bound B, the level Λ, the share ζ and the deviation D₂ of a pad value. -/
def u₁ : ℝ := log 2 / 2 ^ ρ.g
def ϱ : ℝ := exp (-ρ.u₁)
def B : ℝ := ρ.bnd / 10 ^ 4
def Λ : ℝ := ρ.level / 10 ^ 3
def ζ : ℝ := 1183 ^ 2 / ρ.V
def D₂ : ℝ := √(2 ^ 31 * (1 + 2 ^ 28 + 2 ^ 56 + 2 ^ 84)) * (log 2 / 2 ^ 65)
/-- The exact law of a nonce: the Gaussian of covariance Σ, given that its image lies on the grid. -/
def exactNonce (A : Mat) : PMF Pair := given (wide 1 ρ.V 0) fun y => ρ.OnGrid (image A y)
/-- The exact count n_G for the nonce y, the challenge c and the integer share X = 3 x_G. The inner product ⟨y, c x_G⟩ is wt(y, c X) / 96 V, and ν² is
wt(c X, c X) / 288 V. -/
def exactCount (y : Pair) (c : Challenge) (X : Pair) : PMF ℤ :=
  rounded ρ.g ((ρ.Λ / 3 + ρ.B ^ 2 / 2 + wt y (shift c X) / (96 * ρ.V)) / ρ.u₁) (√(ρ.B ^ 2 - wt (shift c X) (shift c X) / (288 * ρ.V)) / ρ.u₁)
/-- The sum of h independent copies of n°, the count of a padded score that is exactly normal. -/
def normalCount (h : ℕ) : PMF ℤ := (∑ i, · i) <$> each h fun _ => rounded ρ.g ((ρ.Λ / 3 + ρ.B ^ 2 / 2) / ρ.u₁) (ρ.B / ρ.u₁)
/-- The masses of E°, the least of hi and a geometric number of ratio ϱ. -/
def idealKit (k : ℕ) : ℝ := if k < ρ.hi then (1 - ρ.ϱ) * ρ.ϱ ^ k else if k = ρ.hi then ρ.ϱ ^ k else 0
/-- For h hidden groups and the sum n' of the known counts: the chance p, the mass f₀ of a miss, the weight wt and the rate q = p / wt. -/
def pass (h : ℕ) (n' : ℤ) : ℝ := ρ.ϱ ^ n' * exp (-(h * ρ.Λ / 3))
def miss (h : ℕ) (n' : ℤ) : ℝ := ∑' n, (ρ.normalCount h n).toReal * max (1 - ρ.ϱ ^ (n' + n)) 0
def weight (h : ℕ) (n' : ℤ) : ℝ := 1 + ∑' n, (ρ.normalCount h n).toReal * max (ρ.ϱ ^ (n' + n) - 1) 0
def rate (h : ℕ) (n' : ℤ) : ℝ := ρ.pass h n' / ρ.weight h n'
/-- Ω at the order α and the cut, on exact scores. -/
def omega (α : ℝ) (cut : ℤ) : ℝ :=
  max (∑' n, (ρ.normalCount 2 n).toReal * if cut ≤ n then ρ.weight 1 n ^ α - 1 else 0) (ρ.weight 3 0 ^ α - 1)
/-- The bound N_A on the normaliser of the grid, from the constant c of the row. -/
def norm : ℝ := 2 ^ 64 / (ρ.c * √(2 * π * ρ.V))
/-- The row has cells, or a grid whose exact draw is a law and is kept with a chance γ₀ of 0.06 or more (Lemma 5). -/
def Gridded : Prop := ρ.L = 0 ∨ ρ.L ∣ 523776 ∧ (∀ a, normaliser ρ.step ρ.V a ≤ ρ.norm) ∧ 0.06 ≤ (16 * ρ.L / (q * ρ.norm)) ^ 1536
end Row

/-- The Rényi divergence of order 2^14 of p from p' has a logarithm of at most l. -/
def Close {β : Type} (l : ℝ) (p p' : PMF β) : Prop := 0 ≤ l ∧ renyi (2 ^ 14) p p' ≤ .ofReal (exp ((2 ^ 14 - 1) * l))
namespace Draws
variable (D : Draws) (ρ : Row)
/-- The laws of a piece, a nonce and a count, given that the draw does not fail. -/
def pieceLaw : PMF Pair := sure D.piece
def nonceLaw (A : Mat) : PMF Pair := sure (D.nonce A <$> D.coins)
def countLaw (y : Pair) (c : Challenge) (X : Pair) : PMF ℤ := (·.elim 0 fun ξ => D.count ξ y c X) <$> given D.noise (·.isSome)
/-- The premise on a piece and on a nonce, at the divergences δp and δn. Some draw of each does not fail, and a nonce is short and lies on the grid. -/
structure Near (δp δn : ℝ) : Prop where
  piece : (∃ x, some x ∈ D.piece.support) ∧ Close δp D.pieceLaw ρ.dist.exact
  nonce : ∀ A, Good A → Close δn (D.nonceLaw A) (ρ.exactNonce A)
  short : ∀ A, (∃ x ∈ D.coins.support, (D.nonce A x).isSome) ∧
    ∀ x y, D.nonce A x = some y → size y.1 < 2 ^ 22 ∧ size y.2 < 2 ^ 20 ∧ ρ.OnGrid (image A y)
/-- The premise on the count and on the number of a kit, at the divergence δc and the excess εE. -/
structure Scores (δc εE : ℝ) : Prop where
  count : (∃ ξ, some ξ ∈ D.noise.support) ∧ ∀ A x y o X, D.nonce A x = some y → Filter (sampleInBall o) → ρ.Passes X →
    Close δc (D.countLaw y (sampleInBall o) X) (ρ.exactCount y (sampleInBall o) X)
  kit : 0 ≤ εE ∧ ∀ k, D.kit k ≤ .ofReal ((1 + εE) * ρ.idealKit k)
end Draws
end Ogive
