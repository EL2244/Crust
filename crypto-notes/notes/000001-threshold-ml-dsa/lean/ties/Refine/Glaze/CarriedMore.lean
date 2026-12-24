import Refine.Glaze.Carried
import Refine.Glaze.Proof.Carried.More.Replies
import Refine.Glaze.Proof.Carried.More.Own
import Refine.Glaze.Proof.Carried.More.Dealt
/-! # The carried game: its replies and the join to the code -/
namespace Refine.Glaze.Carried
open Play

theorem repliesInForm : Play.SameReplies := sameReplies_of handles
theorem besideCode : Play.SameAsOwn ∧ Play.DealtIn := ⟨sameAsOwn, dealtIn⟩

end Refine.Glaze.Carried
