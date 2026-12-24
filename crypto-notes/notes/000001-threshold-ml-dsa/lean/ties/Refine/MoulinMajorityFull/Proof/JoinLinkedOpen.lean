import Refine.MoulinMajorityFull.Proof.JoinLinkedWire
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Cored
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Msg
variable {G : Setup} {k : Kit G} {X : Tables} {ch : Pick}

theorem opening_lets (j data) : Lets k X ch (startRun k j data) := by
  unfold startRun
  dsimp only
  repeat' first
      | with_reducible refine lt_bind ?_ fun _ => ?_ | with_reducible refine lt_mapM fun _ => ?_
      | with_reducible exact lv_fail | with_reducible exact lv_pure trivial | with_reducible exact lt_put _ _ _
      | with_reducible exact lt_hash _ _ | with_reducible exact lt_need _ | with_reducible exact lt_keyHash _
      | with_reducible refine lt_down _ ?_ | with_reducible exact lt_get | with_reducible exact lt_set _
      | with_reducible exact lt_modify | split | exact id
end Refine.MoulinMajorityFull.Cored
