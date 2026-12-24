import Refine.MoulinSealedBound.Proof.RepliesFirst
import Refine.MoulinSealedBound.Proof.RepliesEarly
import Refine.MoulinSealedBound.Proof.RepliesLate
import Refine.MoulinSealedBound.Proof.WrapperOpens
import Refine.MoulinSealedBound.Inner.Claim
/-! # Batches on the code -/
namespace Refine.MoulinSealedBound
theorem replies (G V) (F : Fixed G V) (hF : F.Good) : F.Replies := fun _ _ _ _ pl _ armed _ _ _ h sh hy hp => by
  cases pl with
  | first => exact Fixed.replies_first hF armed h sh hy hp
  | early => exact Fixed.replies_early hF armed h sh hy hp
  | locked => exact Fixed.replies_locked hF armed h sh hy hp
  | spread => exact Fixed.replies_spread hF armed h sh hy hp
  | listed => exact Fixed.replies_listed hF armed h sh hy hp
theorem batch_holds : BatchPart := batchPart Refine.Moulin.Shut.inner_holds replies
end Refine.MoulinSealedBound
