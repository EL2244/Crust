import Common.Ladder.Statement.Pruned
import Common.Ladder.Proof.OneOracle
import Common.Ladder.Proof.OracleLaw
import Common.Tools.Same
/-! # The step to the published form of SelfTargetMSIS for pruned solvers -/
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
theorem Ladder.pruned : Ladder.Pruned := fun B n h => by
  obtain ⟨o1, o2⟩ := Ladder.oneOracle 724481 n (fun a t => prune (B a t)) (by norm_num) fun a t => prune_calls (h a t)
  have o3 := Ladder.uniform_ball.2.2.2 724481 (n + 2) _ o2
  have e : World.rom.stmsis65 B = World.rom.stmsis 724481 724481 fun a t => prune (B a t) := by
    unfold World.stmsis65 World.stmsis
    refine Prog.Same.pr (Prog.Same.right _ fun a => Prog.Same.right _ fun t => ?_) _
    exact Prog.Same.left (Prog.Same.of_alike (prune_alike _)).symm _
  refine ⟨e.trans_le ?_, o2⟩
  unfold Ladder.oracleLoss Ladder.stmsisPublished
  push_cast at o1 o3 ⊢
  rw [add_assoc (n : ℝ) 2 1, show (2 : ℝ) + 1 = 3 by norm_num] at o3
  exact o1.trans ((add_le_add_left o3 _).trans_eq ((add_assoc ..).trans (congrArg _ (add_comm ..))))
theorem Ladder.pruneIsIdle : Ladder.PruneIsIdle := fun B => by
  unfold Ladder.stmsisPublished stmsisOne
  refine Prog.Same.pr (Prog.Same.right _ fun A => Prog.Same.right _ fun t => Prog.Same.left ?_ _) _
  unfold Ladder.toOne
  exact Prog.Same.right _ fun rho => Prog.Same.left ((Prog.Same.of_alike (prune_alike _)).serve _ _) _
end Common
