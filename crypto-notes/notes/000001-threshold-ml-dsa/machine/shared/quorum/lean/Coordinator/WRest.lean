import MoulinProg.SFirst
import MoulinProg.SStep
import MoulinProg.SClose
/-! The entries of the set-up leave a ready store as it is. -/
namespace Threshold.Moulin.Out.W
open E2E hiding Vec Head
open Threshold.Lang Threshold.Moulin Threshold.Num Threshold.JCode Threshold.Code Threshold.JPf
variable (O : Oracle) {pub sec inp msg priv coins : Vec} {R : Events → Prop} (z : rd pub 0 = 4) (r : R [.commit (pub.toList, sec.toList), .reply [] []])
include z r
theorem first_rests : j_firste.Gives O [pub, sec, inp, msg, priv, coins] R := by
  vc_start
  vc_step 1
  · rw [rd_of_le (by omega)] at z; cases z
  vc_step 2
  · vc; exact r
  · omega
theorem close_rests : j_closee.Gives O [pub, sec, inp, msg, priv, coins] R := by
  vc_start
  vc_step 1
  · rw [rd_of_le (by omega)] at z; cases z
  vc_step 2
  · vc; exact r
  · omega
theorem handed_rests : j_handede.Gives O [pub, sec, inp, msg, priv, coins] R := by
  vc_start
  vc_step 1
  · rw [rd_of_le (by omega)] at z; cases z
  vc_step 2
  · vc; exact r
  · omega
theorem step_rests : j_stepe.Gives O [pub, sec, inp, msg, priv, coins] R := Step.refuses O pub sec inp msg priv coins (by omega) r
end Threshold.Moulin.Out.W
