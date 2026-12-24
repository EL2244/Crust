import Refine.RimeEarned.Proof.Guards.Pieces
import Refine.RimeEarned.Proof.Guards.Store
import Refine.RimeEarned.Proof.Guards.Add
import Refine.RimeEarned.Proof.Guards.Rests
import Refine.RimeEarned.Proof.Guards.Lagrange
import Refine.RimeEarned.Proof.Guards.Deal
import Refine.RimeEarned.Proof.Guards.Row
import Refine.RimeEarned.Proof.Groups.Run.State
/-! # The tests on values in memory, two forms of a rest, and the sums of shares -/
namespace Refine.RimeEarned
open Guards
theorem guards_all : Guards :=
  ⟨fun _ C => ⟨fun x g j set k h hk => ⟨pieces_refuse x g j set k h hk, pieces_refuse x g j set k h hk⟩, pieces_read C,
      fun x g j set b t k hb ht hk h => ⟨groups_refuse x g j set b t k hb ht hk h, groups_refuse x g j set b t k hb ht hk h⟩,
      pieces_named, groups_named,
      fun x row _ _ hi hc hr lc lr => Groups.held_any C x row hi hc hr lc lr, row_read, run_refuses,
      Groups.Rn.waiting_call, fun id i b hi => Groups.tag_spec id i hi b, body_any, deal_tests⟩,
    rests_agree, Add.pieces_add, groups_add, dealt_add⟩
end Refine.RimeEarned
