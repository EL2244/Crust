import MoulinTables.Statement.Retried
import MoulinTables.Witness.Rate
import MoulinCores.Proof.Hash.Ruled
import Common.Tools.Given

/-! # A key that is drawn until it passes its test -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Classical

theorem retried_le (f : Key → P Prop) : keyShare * Pr (sample passingKey >>= f) ≤ Pr (sample (ideal Stock.key) >>= f) := by
  have share : (ideal Stock.key).toOuterMeasure {key | KeyTest key.2} = Stock.key.toOuterMeasure {s | KeyTest s} := by
    rw [← mean_ind, ← mean_ind]; simp only [ideal, mean_bind', mean_pure', mean_const]
  rw [MoulinCores.Hash.pr_sample, MoulinCores.Hash.pr_sample, keyShare, ← share, ← ENNReal.toReal_mul, passingKey, mul_mean_given]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun k _ => ?_)) (mean_mono _ fun k _ => by split <;> simp)
  exact ENNReal.ofReal_le_one.2 (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _))
theorem retried : Retried := ⟨Witness.shares_ge.1, fun _ _ _ _ _ => retried_le _, fun _ _ _ _ _ => retried_le _⟩

end MoulinTables
