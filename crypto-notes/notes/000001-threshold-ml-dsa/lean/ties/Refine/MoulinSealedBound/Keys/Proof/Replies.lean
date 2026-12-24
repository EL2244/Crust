import Refine.MoulinSealedBound.Keys.Proof.RepliesEarly
import Refine.MoulinSealedBound.Keys.Proof.RepliesMore
import Refine.MoulinSealedBound.Keys.Proof.RepliesFirst
/-! # Key generation: the claims on the side of the process -/
noncomputable section
namespace Refine.MoulinSealedBound.Keys
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Bid Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.Keys MoulinMajority.Sealed.OnBytes.Keys.Making
open MoulinMajority.Sealed.OnBytes.Keys.RealKem (Purse decaps encaps)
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
end Refine.MoulinSealedBound.Keys
