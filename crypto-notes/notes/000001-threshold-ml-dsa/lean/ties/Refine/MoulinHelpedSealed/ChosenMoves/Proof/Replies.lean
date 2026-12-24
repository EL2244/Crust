import Refine.MoulinHelpedSealed.ChosenMoves.Proof.RepliesEarly
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.RepliesMore
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.RepliesFirst
/-! # Key generation: the claims on the side of the process -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open Refine.Helped (Here afterFirst keyIn Sound RoundOk)
open Refine.Helped.ShutKey (Place InnerAt Shown keyAfter greeting)
open Refine.Helped.Key (keepAt moveSent passed after24 after25 after26 after27 after28)
open MoulinHelped.Sealed.OnBytes (taggers unframe Face tagIn Listing lastEntry commits faceAt)
open MoulinHelped.ByteBlame.Road.Sight (Alike)
open MoulinHelped.Sessions (Memory Mac)
open Refine.MoulinHelpedSealed.Ev (sendP tookLate)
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
end Refine.MoulinHelpedSealed.ChosenMoves
