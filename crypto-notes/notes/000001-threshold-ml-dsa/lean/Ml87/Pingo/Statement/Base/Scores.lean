import Pingo.Coin.Statement.Rows
import Ml87.Glaze.JointTest.Statement.Mix
import Ml87.Glaze.Common.Lattice
import Ml87.Glaze.Pingo.Scores.Proof.ShellsSpec
-- A copy of parts of `Pingo.Scores.Statement.Shells`, `Rounding` and `Attempt`, with no constant changed.
/-! # Rank and shells, and the score on the grid -/
noncomputable section
namespace Pingo.Scores
open MeasureTheory ProbabilityTheory Real Common Glaze JointTest Pingo.Coin Finset
/-- `M`, the number of ranks. -/
abbrev ranks : ℕ := 2 ^ 32
/-- The uniform distribution on `[0, M)`, of `u` and of the shift `σ`. -/
def shift : PMF ℤ := interval 0 (ranks - 1)
/-- The rank `(u + σ) mod M`, for any integers. -/
def rank (u σ : ℤ) : ℤ := (u + σ) % ranks
/-- `M p_l`, an integer. It is zero from `l = 16` on. -/
def start (l : ℕ) : ℕ := [2 ^ 32, 3 * 2 ^ 30, 2 ^ 31, 3 * 2 ^ 29, 2 ^ 30, 5 * 2 ^ 27, 3 * 2 ^ 27, 3 * 2 ^ 26, 3 * 2 ^ 25,
  5 * 2 ^ 23, 2 ^ 24, 2 ^ 22, 2 ^ 19, 2 ^ 15, 2 ^ 9, 1].getD l 0
/-- `p_l`, the tail chance at which shell `l` begins. -/
def chance (l : ℕ) : ℝ := start l / ranks
/-- The shell of a rank, as a signer computes it: the count of `l` in `1, …, 15` with `r < M p_l`. -/
def shell (r : ℤ) : ℕ := #{l ∈ Icc 1 15 | r < start l}
/-- The chance `2⁻⁸⁶` that is cut from the upper tail. -/
def cut : ℝ := 2⁻¹ ^ 86
/-- `e_c = (1 - 2⁻⁸⁶)⁻¹`, the price of the cut. -/
def cutFactor : ℝ := (1 - cut)⁻¹
/-- The radius at which shell `l` begins: the least `r ≥ 0` with an uncut tail chance of at most `2⁻⁸⁶ + (1 - 2⁻⁸⁶) p_l`. -/
def edge (n l : ℕ) : ℝ := sInf {r | 0 ≤ r ∧ tail n r ≤ cut + (1 - cut) * chance l}
/-- `q_l`, the radius at which shell `l` ends. The last one, `q₁₅`, is the cut. -/
def reach (n l : ℕ) : ℝ := edge n (l + 1)
/-- `H_l`, the integers that stand for `⌈2¹² q_l⌉` in the relation, as the specification prints them. -/
def ends (l : ℕ) : ℕ := [63636, 65579, 66504, 67542, 68525, 69432, 70491, 71416, 72454, 73427, 74743, 76474, 78477, 81068,
  84377, 98377].getD l 0

/-! ## The score -/
/-- The uniform distribution on `[a, b)`. -/
def even (a b : ℝ) : Measure ℝ := volume[|Set.Ico a b]
/-- The coins of step 7: two values uniform on `[-2⁻¹¹, 2⁻¹¹)` for the dither, and one uniform on `[0, 1)` for the rounding. -/
def coins : Measure ((ℝ × ℝ) × ℝ) := ((even (-2⁻¹ ^ 11) (2⁻¹ ^ 11)).prod (even (-2⁻¹ ^ 11) (2⁻¹ ^ 11))).prod (even 0 1)
/-- `c_ν = (2/δ) ln(sinh ϑ/ϑ)` at `ϑ = 2⁻¹¹ δ`. -/
def offset : ℝ := 2 / delta * log (sinh (2⁻¹ ^ 11 * delta) / (2⁻¹ ^ 11 * delta))
/-- The dither `ν = ν₁ + ν₂ - c_ν`, in units. -/
def nu (x : ℝ × ℝ) : ℝ := x.1 + x.2 - offset
/-- The chance to round up at the fraction `x`. -/
def up (x : ℝ) : ℝ := (exp (delta * x) - 1) / (exp delta - 1)
/-- `Y` rounded to an integer by the coin `w`. -/
def toGrid (Y w : ℝ) : ℤ := ⌊Y⌋ + if w < up (Int.fract Y) then 1 else 0
/-- The score `n`, from `θ̂` in nats and the coins. -/
def score (θ : ℝ) (x : (ℝ × ℝ) × ℝ) : ℤ := toGrid (θ / delta + nu x.1) x.2
/-- The distribution of the score, given `θ̂`. -/
def scoreLaw (θ : ℝ) : PMF ℤ := mix coins fun x => pure (score θ x)
/-- `π₁`, the distribution of a score whose `θ̂` is normal with mean `-B²/2` and variance `B²`. -/
def pi1 (B : ℝ) : PMF ℤ := mix (gaussianReal (-B ^ 2 / 2) (B ^ 2).toNNReal) scoreLaw
/-- The distribution of a sum of independent draws from `π₁`, one for each member of `H`. -/
def honestTotal (H : Type) [Fintype H] (B : ℝ) : PMF ℤ := (indep fun _ : H => pi1 B).map fun n => ∑ i, n i
end Pingo.Scores
