import Refine.MoulinHelpedSealed.Proof.RepliesFirst
import Refine.MoulinHelpedSealed.Proof.RepliesEarly
import Refine.MoulinHelpedSealed.Proof.RepliesLate
import Refine.MoulinHelpedSealed.Proof.WrapperOpens
import Refine.MoulinHelpedSealed.Inner.Claim
/-! # Batches on the code -/
namespace Refine.MoulinHelpedSealed
theorem replies (G V) (F : Fixed G V) (hF : F.Good) : F.Replies := fun _ _ _ _ pl _ armed _ _ _ h sh hy hp => by
  cases pl with
  | first => exact Fixed.replies_first hF armed h sh hy hp
  | early => exact Fixed.replies_early hF armed h sh hy hp
  | locked => exact Fixed.replies_locked hF armed h sh hy hp
  | spread => exact Fixed.replies_spread hF armed h sh hy hp
  | listed => exact Fixed.replies_listed hF armed h sh hy hp
theorem batch_holds : BatchPart := batchPart Refine.Helped.Shut.inner_holds replies
end Refine.MoulinHelpedSealed
