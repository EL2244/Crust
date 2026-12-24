import Ml87.Glaze.Common.Tools.Same
import Ml87.Glaze.Joined.Statement.Pruned
-- The first part of `Common.Ladder.Pruned`, which reads no constant of the format.
/-! # Pruned programs -/
noncomputable section
namespace Common
open Classical
variable {Q α : Type} {R : Q → Type}

/-- A pruned program has the distribution of the program under every host. -/
theorem prune_alike (p : Prog Q R α) : Alike (prune p) p := by
  induction p with
  | ret a => exact .refl _
  | draw p k ih => exact Alike.draw p fun b hb => by simp only [if_pos hb]; exact ih b
  | ask x k ih => exact .ask x ih
/-- A count on the branches that can occur is a count on every branch of the pruned program. -/
theorem prune_calls {o : Q → Bool} {p : Prog Q R α} {n : ℕ} (h : Law.Calls o p n) : (prune p).Calls o n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b => ih _ (h _ (by split_ifs with hb; exacts [hb, p.support_nonempty.some_mem]))
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

end Common
