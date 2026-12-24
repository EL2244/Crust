import Refine.MoulinHelpedSealed.Keys.Proof.RepliesEarly
import Refine.MoulinHelpedSealed.Keys.Proof.RepliesMore
import Refine.MoulinHelpedSealed.Keys.Proof.RepliesFirst
/-! # Key generation: the claims on the side of the process -/
noncomputable section
namespace Refine.MoulinHelpedSealed.Keys
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Bid Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinHelped.Sealed.OnBytes.Keys MoulinHelped.Sealed.OnBytes.Keys.Making
open MoulinHelped.Sealed.OnBytes.Keys.RealKem (Purse decaps encaps)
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
    lasts := fun _ _ _ _ _ s m h => h.lasts s m
    first := fun b period seed sent hi hf => Machine.beside_first b period seed sent hi hf
    replies := fun b a H pl s armed y inner row seed k o h sh hy hp => fun hs => by
      have g : M.Given b a H pl s y inner row seed := ⟨hM, k, o, h, sh, hy, hp, hs⟩
      show M.RepliesAt b a H pl armed y inner row seed
      cases pl with
      | early k =>
        by_cases z : H.l.n = 0
        · exact Machine.replies_first g z armed
        · exact Machine.replies_early g z armed fun x n => (Machine.wide_eq sh.task n (g.seed (h.1.depth.trans n)) ..).symm
      | late => exact Machine.replies_late g armed
      | stored => exact Machine.replies_stored g armed }⟩
end Refine.MoulinHelpedSealed.Keys
