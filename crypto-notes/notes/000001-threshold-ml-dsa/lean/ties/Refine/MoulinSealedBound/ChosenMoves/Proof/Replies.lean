import Refine.MoulinSealedBound.ChosenMoves.Proof.RepliesEarly
import Refine.MoulinSealedBound.ChosenMoves.Proof.RepliesMore
import Refine.MoulinSealedBound.ChosenMoves.Proof.RepliesFirst
/-! # Key generation: the claims on the side of the process -/
noncomputable section
namespace Refine.MoulinSealedBound.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.ChosenMoves MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinMajority.Sessions (types Shares)
open Refine.Moulin (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open Refine.Moulin (Here afterFirst keyIn Sound RoundOk)
open Refine.Moulin.ShutKey (Place InnerAt Shown keyAfter greeting)
open Refine.Moulin.Key (keepAt moveSent passed after24 after25 after26 after27 after28)
open MoulinMajority.Sealed.OnBytes (taggers unframe Face tagIn Listing lastEntry commits faceAt)
open MoulinMajority.ByteBlame.Road.Sight (Alike)
open MoulinMajority.Sessions (Memory Mac)
open MoulinMajority.Sealed.Core (sendP tookLate)
variable {G : Setup} {α : Type}
theorem repliesPart : RepliesPart := fun G M hM => ⟨M.Beside,
  { standing := fun _ _ _ _ h => h.1
    aged := fun _ _ _ _ n h => h.aged n
    lasts := fun _ _ _ _ _ s h => h.lasts s
    first := fun b period seed sent y y' hf kn => Machine.beside_first hM b period seed sent y y' hf kn
    replies := fun b a H pl s armed y inner row seed k o h sh hy hp => fun hs => by
      have g : M.Given b a H pl s y inner row seed := ⟨hM, k, o, h, sh, hy, hp, hs⟩
      show M.RepliesAt b a H pl armed y inner row seed
      cases pl with
      | early k =>
        by_cases z : H.l.n = 0
        · exact Machine.replies_first g z armed
        · exact Machine.replies_early g z armed fun x n => (Machine.wide_eq hM h.1.listed sh.task n (g.seed (h.1.depth.trans n)) ..).symm
      | late => exact Machine.replies_late g armed
      | stored => exact Machine.replies_stored g armed }⟩
end Refine.MoulinSealedBound.ChosenMoves
