import Refine.RimeEarned.Statement.ShownAtOpen
import Refine.RimeEarned.Proof.Group.Shown
import Refine.RimeEarned.Proof.Paired
/-! # Open tests the sum shown -/
namespace Refine.RimeEarned
open Aeneas Aeneas.Std Result Rust rime_earned RimeCapped Basics
theorem shown_all : Shown := ⟨shown_reads, fun y x u f set b hx hg h => by
  unfold session.Committed.open session.open_step session.open_tests respond.still_sound
  rw [array_ne, bind_tc_ok, if_neg (by simp)]
  simp only [h, hx, hg, if_true, Bool.false_eq_true, if_false, branch_ok, branch_err, residual_err, bind_tc_ok, session.ended,
    Std.uncurry_apply_pair]⟩
end Refine.RimeEarned
