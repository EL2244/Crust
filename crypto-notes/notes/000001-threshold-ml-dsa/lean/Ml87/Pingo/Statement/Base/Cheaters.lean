import Glaze.Statement.Forced
import Ml87.Glaze.Common.Tools.Mean
import Ml87.Pingo.Statement.Base.Relation
-- A copy of `Pingo.Scores.Statement.Cheaters`, cut to what is used here, with no constant changed.

/-! # Pingo: the cheaters' scores and the mean mass of the lack -/
noncomputable section
namespace Pingo.Scores
open MeasureTheory Finset Classical Glaze JointTest Pingo.Coin Pingo.Relation
open Common hiding Vec
open scoped ENNReal
/-- The distribution of `(l, ω)`: a shell with its due chance, and the first coordinate of an independent uniform unit vector. -/
def free : Measure (ℕ × ℝ) := (shift.map shell).toMeasure.prod (projLaw 256 1)
/-- The largest stretch. -/
def stretch : ℝ := 1 + 1 / 2 ^ 10
/-- The distribution of `m̄⁺` of one cheater. -/
def topLaw (r : Row) : PMF ℤ := mix free fun x => pure (upper (dev r) (mu r) stretch (reach 257 x.1) x.2)
/-- The distribution of `m̄⁻` of one cheater. -/
def bottomLaw (r : Row) : PMF ℤ := mix free fun x => pure (lower (dev r) (mu r) stretch (reach 257 x.1) x.2)
/-- `m̄⁺`, the sum over independent cheaters. -/
def tops (J : Type) [Fintype J] (r : Row) : PMF ℤ := (indep fun _ : J => topLaw r).map fun m => ∑ j, m j
/-- `m̄⁻`, the sum over independent cheaters. -/
def bottoms (J : Type) [Fintype J] (r : Row) : PMF ℤ := (indep fun _ : J => bottomLaw r).map fun m => ∑ j, m j
/-- `E[δ⁺(m̄⁺) + δ⁻(m̄⁻)]` for the cheaters `J` and an honest total from `p`. -/
def lackMean (J : Type) [Fintype J] (r : Row) (p : PMF ℤ) : ℝ≥0∞ :=
  mean (tops J r) (r.deltaPlus p) + mean (bottoms J r) (r.deltaMinus p)
/-- The chance that `n_H + m̄⁺` passes 7.3 nats, plus the chance that `n_H + m̄⁻` lies below `-7.3` nats. -/
def tailMean (J : Type) [Fintype J] (r : Row) (p : PMF ℤ) : ℝ≥0∞ :=
  mean (tops J r) (fun m => mean p fun n => ind (7.3 < (n + m : ℤ) * delta)) +
    mean (bottoms J r) fun m => mean p fun n => ind ((n + m : ℤ) * delta < -7.3)
/-- The largest value over the numbers `k ≤ min(f, T' - 1)` of cheaters among the `T'` active signers. -/
def worst (r : Row) (g : (J : Type) → [Fintype J] → Row → PMF ℤ → ℝ≥0∞) : ℝ≥0∞ :=
  (range (min r.f (r.active - 1) + 1)).sup fun k => g (Fin k) r (honestTotal (Fin (r.active - k)) (dev r))
/-- `Z` of the theorem. -/
def rowZ (r : Row) : ℝ := 1 + (1 + 1 / 10 ^ 5) * (worst r lackMean).toReal
/-- The bound on the chance of a total beyond 7.3 nats, with the same factor for computed rotations. -/
def rowTail (r : Row) : ℝ := (1 + 1 / 10 ^ 5) * (worst r tailMean).toReal
end Pingo.Scores
