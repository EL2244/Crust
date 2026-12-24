import Refine.Chain.Proof.ClientAux
import Refine.Chain.Proof.List
/-! # Evidence of a double vote -/
namespace Refine.Chain
open Aeneas Aeneas.Std Aeneas.Std.WP Classical chain_core
open _root_.Consensus (Suite Header Term Member Cert Subject Proposal Setting Log Call Reason Allowed Accepted Link ascii
  be faults quorum digest message Passes Evidence Conflict Follows IsLast epochOf)
open Reading

variable {S : Suite} [Ext]

omit [chain_core.Ext] in
@[step] theorem rivals_spec (a b : vote.Proposal) :
    evidence.rivals a b ⦃ r => r = true ↔ a.epoch = b.epoch ∧ a.view = b.view ∧ toProposal a ≠ toProposal b ⦄ := by
  have hp : toProposal a = toProposal b ↔
      a.epoch = b.epoch ∧ a.view = b.view ∧ a.parent = b.parent ∧ a.payload.val = b.payload.val := by
    simp only [toProposal, Proposal.mk.injEq, num_eq, Rust.bytes_inj]
  unfold evidence.rivals
  split
  case isFalse h1 => simp [h1]
  case isTrue h1 =>
  split
  case isFalse h2 => simp [h2]
  case isTrue h2 =>
  split
  case isTrue h3 =>
    have h3' : a.parent ≠ b.parent := by simpa using h3
    simp [h1, h2, hp, h3']
  case isFalse h3 =>
  have h3' : a.parent = b.parent := (UScalar.eq_equiv ..).2 (by simpa using h3)
  step with same_spec as ⟨c, hc⟩
  rw [Rust.deref_val, Rust.deref_val] at hc
  simp only [h1, h2, h3', true_and, ne_eq, hp, ← hc, decide_eq_true_eq]

omit [chain_core.Ext] in
@[step] theorem conflict_spec (a b : vote.Subject) :
    evidence.conflict a b ⦃ r => r = true ↔ ∃ e, Conflict e (toSubject a) (toSubject b) ⦄ := by
  have rival : ∀ p r : vote.Proposal, (p.epoch = r.epoch ∧ p.view = r.view ∧ toProposal p ≠ toProposal r) ↔
      ∃ e, (toProposal p).epoch = e ∧ (toProposal r).epoch = e ∧ (toProposal p).view = (toProposal r).view ∧
        toProposal p ≠ toProposal r := by
    intro p r
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨_, rfl, num_eq.2 h1.symm, num_eq.2 h2, h3⟩
    · rintro ⟨e, h1, h2, h3, h4⟩
      exact ⟨num_eq.1 (h1.trans h2.symm), num_eq.1 h3, h4⟩
  have skip : ∀ (p : vote.Proposal) (e v : Std.U64), (p.epoch = e ∧ p.view = v) ↔
      ∃ x, num e = x ∧ (toProposal p).epoch = x ∧ (toProposal p).view = num v := by
    intro p e v
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨_, rfl, num_eq.2 h1, num_eq.2 h2⟩
    · rintro ⟨x, h1, h2, h3⟩
      exact ⟨num_eq.1 (h2.trans h1.symm), num_eq.1 h3⟩
  unfold evidence.conflict
  cases a with
  | Notarize p =>
    cases b with
    | Notarize r => exact spec_mono (rivals_spec p r) fun x hx => hx.trans (rival p r)
    | Nullify e v => simp [toSubject, Conflict]
    | Finalize r => simp [toSubject, Conflict]
  | Nullify e v =>
    cases b with
    | Notarize r => simp [toSubject, Conflict]
    | Nullify e' v' => simp [toSubject, Conflict]
    | Finalize r =>
      simp only [toSubject, Conflict, ← skip r e v]
      split <;> simp [*]
  | Finalize p =>
    cases b with
    | Notarize r => simp [toSubject, Conflict]
    | Nullify e v =>
      simp only [toSubject, Conflict, ← skip p e v]
      split <;> simp [*]
    | Finalize r => exact spec_mono (rivals_spec p r) fun x hx => hx.trans (rival p r)

theorem evidence_check_core (hA : Agrees S) (K : committee.Committee) (d : Array Std.U8 48#usize) (i : Std.Usize)
    (s s' : vote.Subject) (sig sig' : Slice Std.U8)
    (hp : payloadLength s + 90 ≤ Usize.max) (hp' : payloadLength s' + 90 ≤ Usize.max) :
    evidence.check K d i s sig s' sig' ⦃ r => r = true ↔ (∃ e, Conflict e (toSubject s) (toSubject s')) ∧
      SignedBy S (toCommittee K) (dig d) (toSubject s).body i.val (Rust.bytes sig.val) ∧
      SignedBy S (toCommittee K) (dig d) (toSubject s').body i.val (Rust.bytes sig'.val) ⦄ := by
  unfold evidence.check
  step with committee_size_spec as ⟨n, hn⟩
  rw [size_eq] at hn
  split
  case isTrue h1 =>
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨_, ⟨m, hm, _⟩, _⟩
    have := (List.getElem?_eq_some_iff.1 hm).1
    rw [size_eq] at this
    scalar_tac
  case isFalse h1 =>
  have hi : i.val < K.members.val.length := by scalar_tac
  step with conflict_spec as ⟨b, hb⟩
  split
  case isFalse hbf =>
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    exact fun hx => hbf (hb.2 hx.1)
  case isTrue hbt =>
  step with committee_members_spec as ⟨ms, hms⟩
  step as ⟨m, hm⟩
  have hseat : (toCommittee K)[i.val]? = some (toMember m) := by
    rw [seat K i.val hi, hm]
    simp [hms]
  have signs : ∀ x g : Common.Bytes, SignedBy S (toCommittee K) (dig d) x i.val g ↔ S.verify (Rust.bytes m.key.val)
      (0 :: 0 :: (ascii "simplex-lists" ++ (dig d).1 ++ be 4 i.val ++ x)) g = true := by
    intro x g
    simp only [SignedBy, hseat, Option.some.injEq, exists_eq_left', toMember]
  have short : ∀ (x : vote.Subject) (y : alloc.vec.Vec Std.U8), payloadLength x + 90 ≤ Usize.max →
      Rust.bytes y.val = (toSubject x).body → (alloc.vec.Vec.deref y).val.length + 65 ≤ Usize.max := by
    intro x y h1 h2
    have h3 := body_length x
    rw [← h2, Rust.bytes_length] at h3
    rw [Rust.deref_val]; omega
  step as ⟨s1, hs1⟩
  step with body_spec s (by omega) as ⟨y, hy⟩
  step with message_spec d i _ (short s y hp hy) as ⟨g, hg⟩
  have hv := hA.verify s1 (alloc.vec.Vec.deref g) sig
  step with hv as ⟨b1, hb1⟩
  rw [Rust.deref_val, hg, Rust.deref_val, hy, hs1, Rust.to_slice_val] at hb1
  split
  case isFalse hbf =>
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    exact fun hx => hbf (hb1 ▸ (signs _ _).1 hx.2.1)
  case isTrue hbt1 =>
  step as ⟨s4, hs4⟩
  step with body_spec s' (by omega) as ⟨y', hy'⟩
  step with message_spec d i _ (short s' y' hp' hy') as ⟨g', hg'⟩
  apply spec_mono (hA.verify s4 (alloc.vec.Vec.deref g') sig')
  intro r hr
  rw [Rust.deref_val, hg', Rust.deref_val, hy', hs4, Rust.to_slice_val] at hr
  rw [hr, ← signs]
  exact ⟨fun hx => ⟨hb.1 hbt, (signs _ _).2 (hb1 ▸ hbt1), hx⟩, fun hx => hx.2.2⟩

@[step] theorem evidence_check_spec (hA : Agrees S) (K : committee.Committee) (d : Array Std.U8 48#usize)
    (i : Std.Usize) (s s' : vote.Subject) (sig sig' : Slice Std.U8)
    (hp : payloadLength s + 90 ≤ Usize.max) (hp' : payloadLength s' + 90 ≤ Usize.max) :
    evidence.check K d i s sig s' sig' ⦃ r =>
      (r = true ↔ (∃ e, Conflict e (toSubject s) (toSubject s')) ∧
        SignedBy S (toCommittee K) (dig d) (toSubject s).body i.val (Rust.bytes sig.val) ∧
        SignedBy S (toCommittee K) (dig d) (toSubject s').body i.val (Rust.bytes sig'.val)) ∧
      ∀ T : Term, toCommittee K = T.seats → dig d = T.domain S →
        (r = true ↔ Evidence S T i.val (toSubject s) (Rust.bytes sig.val) (toSubject s') (Rust.bytes sig'.val)) ⦄ :=
  spec_mono (evidence_check_core hA K d i s s' sig sig' hp hp') fun _ h =>
    ⟨h, fun _ hK hd => by rw [h, hK, hd]; rfl⟩

theorem evidences (hA : Agrees S) : Evidences S :=
  ⟨conflict_spec, evidence_check_spec hA⟩

end Refine.Chain
