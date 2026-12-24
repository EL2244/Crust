import Refine.MoulinHelpedSealed.Keys.Proof.RepliesRead
/-! # Key generation in helped Moulin: what stays over a reply, an age and a larger purse -/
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
open Refine.Helped.Tags (testRest tagTest_eq) in
/-- The rest of the tag test and the store under the number n. -/
theorem rest_renum (t : MoulinHelped.Task G) (i : Party G) (n : ℕ) (x s) (key : KeyInfo) : ∀ j z r l,
    ((fun _ => none) <$> testRest t i n 6 x s 0 (storing t.parties { key with runNo := n, keyNo := n } x) j z r l : PostCommit G (Option ReadyBatch)) =
      renum n (testRest t i 0 6 x s 0 (storing t.parties key x) j z r l)
  | 0, z, r, l => by
    simp only [testRest]
    cases fit G.point t.testers (t.degree true) l with
    | none => rfl
    | some c => simp only [Option.elim_some]; split_ifs <;> rfl
  | j + 1, z, r, l => by
    simp only [testRest]
    cases fit G.point t.testers (t.degree true) l with
    | none => rfl
    | some c => exact congrArg (PartySteps.send _) (funext₂ fun r l => rest_renum t i n x s key j _ r l)
theorem tagged_renum (t : MoulinHelped.Task G) (i : Party G) (n : ℕ) (d) (key : KeyInfo) : ((fun _ => none) <$> (tagTest t i n 6 (keyTagged d) (skip (4253, 2597) d) 0 >>=
    fun _ => storing t.parties { key with runNo := n, keyNo := n } (keyTagged d)) : PostCommit G (Option ReadyBatch)) = renum n (Refine.Helped.Key.tagged t i d key) := by
  rw [Refine.Helped.Key.tagged, Refine.Helped.Tags.tagTest_eq, Refine.Helped.Tags.tagTest_eq]
  exact congrArg (PartySteps.send _) (funext₂ fun r l => rest_renum t i n _ _ _ 3 [] r l)
/-- The steps past the commit point under the number n. -/
theorem keying_renum (t : MoulinHelped.Task G) (i : Party G) (sid : Dig) (n : ℕ) : ((fun _ => none) <$> keygenFinish t i sid n n : PostCommit G (Option ReadyBatch)) =
    .send { body := fun o => { sum := Refine.Helped.Key.moving t i o } } fun r l => renum n (after24 t i sid r l) := by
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
        show ((fun _ => none) <$> (MoulinHelped.require (Refine.Helped.Key.Small t a) >>= fun _ => MoulinHelped.require (Refine.Helped.Key.Tied t g r.sum a) >>= _) : PostCommit G (Option ReadyBatch)) =
          renum n (if Refine.Helped.Key.Small t a then if Refine.Helped.Key.Tied t g r.sum a then _ else _ else _)
        unfold MoulinHelped.require
        split_ifs
        · exact tagged_renum t i n r.sum (Refine.Helped.Key.keyMade t (Refine.Helped.Key.omegaOf c) a)
        all_goals rfl
namespace Machine
variable {M : Machine G} {b b' : Purse G} {a : Held G} {H : Here G} {pl : Place G} {y inner : Bytes} {row : List Dig}
theorem Beside.aged (h : M.Beside b a H pl) (n : ℕ) : M.Beside b { a with proc.age := n } H pl := by
  obtain ⟨s, p⟩ := h
  refine ⟨⟨s.task, s.member, s.live, s.depth, s.waits, s.party, s.owns, s.self, s.formed, s.begun⟩, ?_⟩
  have lt {c} (e : M.Late b a H c) : M.Late b { a with proc.age := n } H c := ⟨e.batch, e.load, e.task, e.count, e.last, e.quiet⟩
  cases pl with
  | early k =>
    by_cases z : H.l.n = 0
    · obtain ⟨e, r⟩ := (if_pos z).mp p
      exact (if_pos z).mpr ⟨⟨e.batch, e.phases, e.past, e.ring, e.parts, e.state, e.sent⟩, r⟩
    · obtain ⟨c, e, r⟩ := (if_neg z).mp p
      exact (if_neg z).mpr ⟨c, ⟨e.batch, e.phases, e.transcript, e.count, e.last, e.own, e.quiet, e.pads⟩, r⟩
  | late sid keep k => obtain ⟨u, v, v', c, e, r⟩ := p; exact ⟨u, v, v', c, lt e, r⟩
  | stored => obtain ⟨c, key, e, r⟩ := p; exact ⟨c, key, lt e, r⟩
theorem Beside.lasts (h : M.Beside b a H pl) (hs : b'.seed = b.seed) (hm : b.made <+: b'.made) : M.Beside b' a H pl := by
  obtain ⟨s, p⟩ := h
  obtain ⟨ow, un⟩ := (wishes G M b).2.2.2 b' a.ring hs hm s.owns
  have ky (j) : M.keyAt b' j (a.ring j) = M.keyAt b j (a.ring j) := congrFun (congrArg (·.store.2.1) (un [] [])) j
  refine ⟨⟨s.task, s.member, s.live, s.depth, s.waits, s.party, ow, s.self, s.formed, fun z => by simpa only [ky] using s.begun z⟩, ?_⟩
  have lt {c} (e : M.Late b a H c) : M.Late b' a H c := ⟨e.batch, e.load, e.task, e.count, e.last, e.quiet⟩
  cases pl with
  | early k =>
    by_cases z : H.l.n = 0
    · obtain ⟨e, r⟩ := (if_pos z).mp p
      exact (if_pos z).mpr ⟨⟨e.batch, e.phases, e.past, e.ring, e.parts, e.state, fun j m => ⟨(e.sent j m).1, hm.subset (e.sent j m).2⟩⟩, r⟩
    · obtain ⟨c, e, r⟩ := (if_neg z).mp p
      exact (if_neg z).mpr ⟨c, ⟨e.batch, e.phases, e.transcript, e.count, e.last, e.own, e.quiet, e.pads⟩, r⟩
  | late sid keep k => obtain ⟨u, v, v', c, e, r⟩ := p; exact ⟨u, v, v', c, lt e, r⟩
  | stored => obtain ⟨c, key, e, r⟩ := p; exact ⟨c, key, lt e, r⟩
/-- The state after a reply, past the first. -/
theorem key_later {X : Tables} (n0 : H.l.n ≠ 0) (kem seed : Dig) (x : Cut G) (c tail : Bytes) : let H' := keyAfter X H kem seed x c tail
    H'.l.task = H.l.task ∧ H'.l.party = H.l.party ∧ H'.l.n = H.l.n + 1 ∧ H'.l.attempts = H.l.attempts ∧ H'.l.sid = H.l.sid ∧
    H'.l.digest = List.ofFn (X.hashOf "view" [H.l.digest, c, tail]) ∧ H'.keys = H.keys ∧ H'.past = (H.landingAt X x c).r :: H.past ∧
    H'.own.streams = H.own.streams ∧ H'.own.received = H.l.task.receives H.l.n H.handed ((H.linkAt X x c).received x) := by
  simp only [keyAfter, Refine.Helped.Shut.rehash, Refine.Helped.Shut.shutView, Here.afterAt, Here.tailAt, Here.landingAt, Here.linkAt, Here.ridAt, Here.own, if_neg n0, true_and, and_true]
  rfl
end Machine
end Refine.MoulinHelpedSealed.Keys
