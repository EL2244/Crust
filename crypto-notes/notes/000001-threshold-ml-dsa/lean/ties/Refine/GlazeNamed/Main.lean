import Refine.GlazeNamed.Proof.Carried.Start
import Refine.GlazeNamed.Proof.Carried.Rounds
import Refine.GlazeNamed.Proof.Carried.Early
import Refine.GlazeNamed.Proof.Carried.Prove
import Refine.GlazeNamed.Proof.Carried.Late
import Refine.GlazeNamed.Proof.Carried.Top
import Refine.GlazeNamed.Proof.Game.Typed
import Refine.GlazeNamed.Proof.Game.Sharp
import Refine.GlazeNamed.Proof.Secure
import Refine.GlazeNamed.Proof.Own.Same
import Refine.GlazeNamed.Proof.Own.Dealt
import Refine.GlazeNamed.Proof.Own.Steer
import Refine.GlazeNamed.Proof.Own.Check
import Refine.GlazeNamed.Proof.Own.Install
import Refine.GlazeNamed.Proof.Carried.Replies
import Refine.GlazeNamed.Proof.Recoded.Top
import Refine.GlazeNamed.Proof.InBytes
import Refine.GlazeNamed.Argument.Proof.Exact.Recover
import Refine.GlazeNamed.Witness.Reach
import Glaze.Centred.Streams.Main
/-! # The bound with a list, files and names, carried to the text of the steps -/
namespace Refine.Glaze.Named
open Play

theorem handles : Handles fun _ => True := fun Y K g pub dealt hg k i a x _ => by
  cases x <;> first
    | exact handles_start Y K g pub dealt hg k i a _ rfl | exact handles_rounds Y K g pub dealt hg k i a _ rfl
    | exact handles_early Y K g pub dealt hg k i a _ rfl | exact late_of handles_prove Y K g pub dealt hg k i a _ rfl
theorem programs : Play.Fair ∧ Play.Typed ∧ Play.Reading ∧ Play.Tabled := ⟨Play.fair, Play.typed, Play.reading, Play.tabled⟩
theorem carriedInForm : Play.Carried := carried_of handles
theorem recoded : Play.Recoded := recoded_of handles
theorem repliesInForm : Play.SameReplies := sameReplies_of handles
theorem secureInForm : Play.Secure := secure_of carriedInForm Play.fair Play.tabled Glaze.Game.Streams.Named.secure
theorem carried : Play.CarriedInBytes := carriedInBytes_of carriedInForm recoded
theorem secure : Play.SecureInBytes := secureInBytes_of secureInForm recoded
theorem closed : Play.ClosedInBytes := closedInBytes_of secureInForm recoded
theorem vetted : Play.Vetted := Play.vetted
theorem exact : Argument.Exact := ⟨Argument.verdict, Argument.cheap, Argument.recovers⟩
theorem besideCode : Play.SameRows ∧ Play.SameAsOwn ∧ Play.DealtIn := ⟨sameRows, sameAsOwn, dealtIn⟩
theorem steering : Play.SameSteer ∧ Play.OwnSteers := ⟨sameSteer, ownSteers⟩
theorem checking : Play.SameCheck := sameCheck
theorem installing : Play.SameInstall := sameInstall
theorem filedMet : Play.FiledMet := Play.filedMet
theorem sameReplies : Play.RepliesInBytes := repliesInBytes_of repliesInForm recoded
theorem reaches : Play.ReachesInBytes := Reach.reaches_of handles

end Refine.Glaze.Named
