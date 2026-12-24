import Refine.MoulinSealedBound.Chosen.Proof.RepliesRead
/-! # Key generation: what stays over a reply, an age and a larger purse -/
noncomputable section
namespace Refine.MoulinSealedBound.Chosen
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinMajority.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinMajority.Sealed.OnBytes.Chosen MoulinMajority.Sealed.OnBytes.Chosen.Making
open MoulinMajority.Sealed.OnBytes.Chosen.RealKem (Purse decaps encaps)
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
/-- The steps past the commit point under the number n. -/
theorem keying_renum (t : MoulinMajority.Task G) (i : Party G) (sid : Dig) (n : ℕ) : ((fun _ => none) <$> keygenFinish t i sid n n : PostCommit G (Option ReadyBatch)) =
    .send { body := fun o => { sum := Refine.Moulin.Key.moving t i o } } fun r l => renum n (after24 t i sid r l) := by
  unfold keygenFinish
  show PartySteps.send _ _ = PartySteps.send _ _
  congr 1; funext r l
  show PartySteps.send _ _ = PartySteps.send _ _
  congr 1; funext r' l
  unfold after25
  show ((fun _ => none) <$> (((fitted t.parties t.f l >>= _) : PostCommit G _) >>= _) : PostCommit G (Option ReadyBatch)) = _
  simp only [fitted]
  cases fit G.point t.parties t.f l with
  | none => rfl
  | some c =>
    show PartySteps.ask _ _ = PartySteps.ask _ _
    congr 1; funext A
    show PartySteps.ask _ _ = PartySteps.ask _ _
    congr 1; funext g
    show PartySteps.send _ _ = PartySteps.send _ _
    congr 1; funext r'' l
    unfold after26
    show ((fun _ => none) <$> ((fitted t.parties t.f l >>= _) >>= _) : PostCommit G (Option ReadyBatch)) = _
    simp only [fitted]
    cases fit G.point t.parties t.f l with
    | none => rfl
    | some own =>
      show PartySteps.send _ _ = PartySteps.send _ _
      congr 1; funext r''' l
      unfold after27
      show ((fun _ => none) <$> (((fitted t.parties t.f l >>= _) : PostCommit G _) >>= _) : PostCommit G (Option ReadyBatch)) = _
      simp only [fitted]
      cases fit G.point t.parties t.f l with
      | none => rfl
      | some a =>
        show ((fun _ => none) <$> (MoulinMajority.require (Refine.Moulin.Key.Small t a) >>= fun _ => MoulinMajority.require (Refine.Moulin.Key.Tied t g r.sum a) >>= _) : PostCommit G (Option ReadyBatch)) =
          renum n (if Refine.Moulin.Key.Small t a then if Refine.Moulin.Key.Tied t g r.sum a then _ else _ else _)
        unfold MoulinMajority.require
        split_ifs <;> rfl
namespace Machine
variable {M : Machine G} {b b' : Purse G} {a : Held G} {H : Here G} {pl : Place G} {y inner : Bytes} {row : List Dig}
theorem Beside.aged (h : M.Beside b a H pl) (n : ℕ) : M.Beside b { a with proc.age := n } H pl := by
  obtain ⟨s, p⟩ := h
  refine ⟨⟨s.task, s.member, s.live, s.depth, s.waits, s.party, s.owns, s.self, s.lists, s.parts, s.begun⟩, ?_⟩
  have lt {c} (e : M.Late b a H c) : M.Late b { a with proc.age := n } H c := ⟨e.batch, e.load, e.task, e.count, e.last, e.quiet⟩
  cases pl with
  | early k =>
    by_cases z : H.l.n = 0
    · obtain ⟨e, r⟩ := (if_pos z).mp p
      exact (if_pos z).mpr ⟨⟨e.batch, e.phases, e.past, e.ring, e.state, e.sent⟩, r⟩
    · obtain ⟨c, e, r⟩ := (if_neg z).mp p
      exact (if_neg z).mpr ⟨c, ⟨e.batch, e.phases, e.transcript, e.count, e.last, e.own, e.quiet, e.pads⟩, r⟩
  | late sid keep k => obtain ⟨u, v, v', c, e, r⟩ := p; exact ⟨u, v, v', c, lt e, r⟩
  | stored => obtain ⟨c, key, e, r⟩ := p; exact ⟨c, key, lt e, r⟩
theorem Beside.lasts (h : M.Beside b a H pl) (hs : b'.seed = b.seed) (hm : b.made <+: b'.made) : M.Beside b' a H pl := by
  obtain ⟨s, p⟩ := h
  obtain ⟨ow, un⟩ := (wishes G M b).2.2.2 b' a.ring hs hm s.owns
  have ky (j) : M.keyAt b' j (a.ring j) = M.keyAt b j (a.ring j) := congrFun (congrArg (·.store.2.1) (un [] []).1) j
  refine ⟨⟨s.task, s.member, s.live, s.depth, s.waits, s.party, ow, s.self, s.lists, s.parts, fun z => by simpa only [ky] using s.begun z⟩, ?_⟩
  have lt {c} (e : M.Late b a H c) : M.Late b' a H c := ⟨e.batch, e.load, e.task, e.count, e.last, e.quiet⟩
  cases pl with
  | early k =>
    by_cases z : H.l.n = 0
    · obtain ⟨e, r⟩ := (if_pos z).mp p
      exact (if_pos z).mpr ⟨⟨e.batch, e.phases, e.past, e.ring, e.state, fun j m => ⟨(e.sent j m).1, by
        have := (e.sent j m).2; split_ifs at this ⊢; exacts [this, hm.subset this]⟩⟩, r⟩
    · obtain ⟨c, e, r⟩ := (if_neg z).mp p
      exact (if_neg z).mpr ⟨c, ⟨e.batch, e.phases, e.transcript, e.count, e.last, e.own, e.quiet, e.pads⟩, r⟩
  | late sid keep k => obtain ⟨u, v, v', c, e, r⟩ := p; exact ⟨u, v, v', c, lt e, r⟩
  | stored => obtain ⟨c, key, e, r⟩ := p; exact ⟨c, key, lt e, r⟩
/-- The state after a reply, past the first. -/
theorem key_later {X : Tables} (n0 : H.l.n ≠ 0) (kem seed : Dig) (x : Cut G) (c tail : Bytes) : let H' := keyAfter X H kem seed x c tail
    H'.l.task = H.l.task ∧ H'.l.party = H.l.party ∧ H'.l.n = H.l.n + 1 ∧ H'.l.attempts = H.l.attempts ∧ H'.l.sid = H.l.sid ∧
    H'.l.digest = List.ofFn (X.hashOf "view" [H.l.digest, c, tail]) ∧ H'.keys = H.keys ∧ H'.past = (H.landingAt X x c).r :: H.past ∧
    H'.own.streams = H.own.streams ∧ H'.own.received = H.l.task.receives H.l.n H.handed ((H.linkAt X x c).received x) := by
  simp only [keyAfter, Refine.Moulin.Shut.rehash, Refine.Moulin.Shut.shutView, Here.afterAt, Here.tailAt, Here.landingAt, Here.linkAt, Here.ridAt, Here.own, if_neg n0, true_and, and_true]
  rfl
end Machine
end Refine.MoulinSealedBound.Chosen
