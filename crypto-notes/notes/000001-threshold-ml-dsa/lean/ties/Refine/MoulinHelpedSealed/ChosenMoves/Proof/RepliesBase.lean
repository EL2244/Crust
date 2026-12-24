import Refine.MoulinHelpedSealed.ChosenMoves.Proof.RepliesRead
/-! # Key generation in helped Moulin: what stays over an age and a larger purse -/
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
open Refine.MoulinHelpedSealed.Keys (restep renum Rests keying_renum follows_next done_at rounding_key tests_key bytes_key knows_key early_key late_key tidy_keep Fit xor_bytes first_fields first_own first_common pointsOf)
open Refine.MoulinHelpedSealed.Keys.Machine (key_later sending_facts sending_quiet sending_restep)
open Refine.MoulinHelpedSealed.Ev (sendP tookLate)
variable {G : Setup} {α : Type}
namespace Machine
variable {M : Machine G} {b b' : Wallet G} {a : Held G} {H : Here G} {pl : Place G} {y inner : Bytes} {row : List Dig}
theorem Beside.aged (h : M.Beside b a H pl) (n : ℕ) : M.Beside b { a with proc.age := n } H pl := by
  obtain ⟨s, p⟩ := h
  refine ⟨⟨s.suits, s.task, s.member, s.live, s.depth, s.waits, s.party, s.owns, s.plain, s.self, s.listed, s.parts, s.knows, s.begun⟩, ?_⟩
  have lt {c} (e : M.Late b a H c) : M.Late b { a with proc.age := n } H c := ⟨e.batch, e.load, e.task, e.count, e.last, e.quiet, e.fresh⟩
  cases pl with
  | early k =>
    by_cases z : H.l.n = 0
    · obtain ⟨e, r⟩ := (if_pos z).mp p
      exact (if_pos z).mpr ⟨⟨e.batch, e.phases, e.past, e.ring, e.state, e.sent⟩, r⟩
    · obtain ⟨c, e, r⟩ := (if_neg z).mp p
      exact (if_neg z).mpr ⟨c, ⟨e.batch, e.phases, e.transcript, e.count, e.last, e.own, e.quiet, e.pads⟩, r⟩
  | late sid keep k => obtain ⟨u, v, v', c, e, r⟩ := p; exact ⟨u, v, v', c, lt e, r⟩
  | stored => obtain ⟨c, key, e, r⟩ := p; exact ⟨c, key, lt e, r⟩
theorem Beside.lasts (h : M.Beside b a H pl) (hg : Grows b b') : M.Beside b' a H pl := by
  obtain ⟨s, p⟩ := h
  obtain ⟨ow, ky, -⟩ := (wishes G M b).2.2.2.1 b' a.ring hg s.owns
  have hm := hg.2.1
  refine ⟨⟨s.suits, s.task, s.member, s.live, s.depth, s.waits, s.party, ow, s.plain, s.self, s.listed, s.parts, M.knows_grows hg s.knows, fun z => by simpa only [ky] using s.begun z⟩, ?_⟩
  have lt {c} (e : M.Late b a H c) : M.Late b' a H c := ⟨e.batch, e.load, e.task, e.count, e.last, e.quiet, e.fresh⟩
  cases pl with
  | early k =>
    by_cases z : H.l.n = 0
    · obtain ⟨e, r⟩ := (if_pos z).mp p
      exact (if_pos z).mpr ⟨⟨e.batch, e.phases, e.past, e.ring, e.state, fun j m => ⟨(e.sent j m).1, by
        have := (e.sent j m).2
        split_ifs at this ⊢; exacts [this, hm.subset this]⟩⟩, r⟩
    · obtain ⟨c, e, r⟩ := (if_neg z).mp p
      exact (if_neg z).mpr ⟨c, ⟨e.batch, e.phases, e.transcript, e.count, e.last, e.own, e.quiet, e.pads⟩, r⟩
  | late sid keep k => obtain ⟨u, v, v', c, e, r⟩ := p; exact ⟨u, v, v', c, lt e, r⟩
  | stored => obtain ⟨c, key, e, r⟩ := p; exact ⟨c, key, lt e, r⟩
end Machine
end Refine.MoulinHelpedSealed.ChosenMoves
