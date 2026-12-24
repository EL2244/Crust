import MoulinHelped.Witness.OnBytes.Take
noncomputable section
namespace MoulinHelped.ByteMove.Ctl
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Witness MoulinHelped.ByteMove.Wit
open Common (Layer Game Nothing)

def s1 : St plainKit := (({ w0 with committees := [(0, data0, rosterHash plainKit (fairTab plainKit) data0)] }, s0.1.2), s0.2)

theorem answers_s1 : Answers plainKit (fairTab plainKit) s0 (.committee 0 data0) (some []) s1 := by
  refine (answers_roster _ _ _ _ _ _ _).2 ?_
  have hok : RosterOk plainKit s0.1.1 0 data0 (rosterHash plainKit (fairTab plainKit) data0) := ok_data0 _
  simp only [rosterStep, if_pos hok]
  rfl

end MoulinHelped.ByteMove.Ctl
