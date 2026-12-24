import Refine.MoulinMajorityFull.Proof.KeyShareRead
import Refine.MoulinMajorityFull.Proof.PartyRefRunsDrop
open Common Refine.MoulinMajorityFull.Rel
open Rust moulin_majority_full.key_share moulin_majority_full.participant moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull.Ref
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Classical Refine.MoulinMajorityFull.Code

variable [X : MoulinMajority.Rust.Ext]

def NeedIs : Need → NeedQ → Prop
  | .Key r, .key d => bytes r.val = d
  | .Batch rec, .batch s b => KeyShareIs X.toTables rec s ∧ Parts.KeyShareOf X (digOf s.called) b rec ∧ s.Fits
  | .Reshare rec n, .reshare s b nb => KeyShareIs X.toTables rec s ∧ Parts.KeyShareOf X (digOf s.called) b rec ∧ s.Fits ∧ HeldAs n nb
  | .Join j, .join jq => JoinIs X.toTables j jq
  | _, _ => False
def AdmitIs (t : task.Task) (o : Option (task.Task × Usize × Need × Bool)) (y : Option (ℕ × NeedQ × Bool)) : Prop :=
  Option.Rel (fun x y => x.1 = t ∧ x.2.1.val = y.1 ∧ NeedIs x.2.2.1 y.2.1 ∧ x.2.2.2 = y.2.2) o y
def OpenIs : core.result.Result (participant.Run × alloc.vec.Vec U8) End → Except EndQ (ℕ × Bytes) → Prop :=
  RefRuns.ResIs fun rm x => Rel.num rm.1 = x.1 ∧ bytes rm.2.val = x.2
def startedShown : core.result.Result (signer.party.Run × alloc.vec.Vec U8) error.Error → Shown
  | .Ok (h, m) => .started (some (h.1.val, Rel.num h.2)) (msgOf (bytes m.val))
  | .Err _ => .started none none

abbrev MTie (p : Participant) (q : RefRuns.QM) : Prop := RefRuns.MIs X p q

omit X in
theorem slice_eq {s s' : Slice U8} (h : bytes s.val = bytes s'.val) : s = s' := Slice.ext _ _ (bytes_injective h)
omit X in
theorem vec_eq {s s' : alloc.vec.Vec U8} (h : bytes s.val = bytes s'.val) : s = s' := alloc.vec.Vec.ext _ _ (bytes_injective h)
omit X in
theorem usize_eq {a b : Usize} (h : a.val = b.val) : a = b := UScalar.eq_of_val_eq h
omit X in
theorem taskIs_fun {b : Bytes} {t t' : task.Task} (h : Parts.TaskIs b t) (h' : Parts.TaskIs b t') : t = t' := by
  obtain ⟨s, hs, e⟩ := h
  obtain ⟨s', hs', e'⟩ := h'
  rw [slice_eq (hs.trans hs'.symm), e'] at e
  exact (Option.some.inj (Result.ok_injective e)).symm
theorem keyShareOf_fun {nm : Dig} {b : Bytes} {r r' : KeyShare} (h : Parts.KeyShareOf X nm b r)
    (h' : Parts.KeyShareOf X nm b r') : r = r' := by
  obtain ⟨s, hs, e⟩ := h
  obtain ⟨s', hs', e'⟩ := h'
  rw [slice_eq (hs.trans hs'.symm), e'] at e
  exact (Option.some.inj (Result.ok_injective e)).symm
omit X in
theorem nats_fun {ty : UScalarTy} {l l' : List (UScalar ty)} (h : nats l = nats l') : l = l' :=
  List.map_injective_iff.2 (fun _ _ e => UScalar.eq_of_val_eq e) h
omit X in
theorem pk_fun {k k' : fips.PublicKey} {rho : Fin 32 → Fin 256} {A : Mat} {T : Vec 6 Fq} (h : PublicKeyIs k rho A T)
    (h' : PublicKeyIs k' rho A T) : k = k' := by
  obtain ⟨⟨m1, m2⟩, t, b⟩ := h
  obtain ⟨⟨m1', m2'⟩, t', b'⟩ := h'
  obtain ⟨⟨mr, me⟩, kt, kb⟩ := k
  obtain ⟨⟨mr', me'⟩, kt', kb'⟩ := k'
  have e1 : mr = mr' := Aeneas.Std.Array.ext _ _ ((fixed_inj mr.property mr'.property).1 (m1.trans m1'.symm))
  have e2 : me = me' := alloc.vec.Vec.ext _ _ (nats_fun (m2.trans m2'.symm))
  have e3 : kt = kt' := alloc.vec.Vec.ext _ _ (nats_fun (t.trans t'.symm))
  have e4 : kb = kb' := Aeneas.Std.Array.ext _ _ (bytes_injective (b.trans b'.symm))
  subst e1 e2 e3 e4; rfl
theorem joinIs_fun {j j' : resharing.approval.Joining} {q : JoinQ} (h : JoinIs X.toTables j q) (h' : JoinIs X.toTables j' q) :
    j = j' := by
  obtain ⟨o, n, k⟩ := h
  obtain ⟨o', n', k'⟩ := h'
  obtain ⟨rho, T, hk, e⟩ := k
  obtain ⟨rho', T', hk', e'⟩ := k'
  have := keyOf_eq rho T
  rw [e, ← e', keyOf_eq] at this
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj this).symm
  obtain ⟨jo, jn, ⟨jk⟩⟩ := j
  obtain ⟨jo', jn', ⟨jk'⟩⟩ := j'
  have e1 : jo = jo' := vec_eq (o.1.trans o'.1.symm)
  have e2 : jn = jn' := vec_eq (n.1.trans n'.1.symm)
  have e3 : jk = jk' := pk_fun hk hk'
  subst e1 e2 e3; rfl

theorem dutyIs_functional {dq : DutyQ batch.Ready Signing} {d d' : runs.Duty} (h : Parts.DutyIs X dq d)
    (h' : Parts.DutyIs X dq d') : d = d' := by
  cases dq <;> cases d <;> cases d' <;> simp only [Parts.DutyIs] at h h'
  · obtain ⟨a1, a2, a3⟩ := h; obtain ⟨b1, b2, b3⟩ := h'
    rw [taskIs_fun a1 b1, usize_eq (a2.trans b2.symm), vec_eq (a3.trans b3.symm)]
  · obtain ⟨a1, a2, a3⟩ := h; obtain ⟨b1, b2, b3⟩ := h'
    rw [taskIs_fun a1 b1, usize_eq (a2.trans b2.symm), keyShareOf_fun a3 b3]
  · obtain ⟨a1, a2, a3, a4⟩ := h; obtain ⟨b1, b2, b3, b4⟩ := h'
    rw [taskIs_fun a1 b1, usize_eq (a2.trans b2.symm), keyShareOf_fun a3 b3, vec_eq (a4.trans b4.symm)]
  · obtain ⟨a1, a2, a3⟩ := h; obtain ⟨b1, b2, b3⟩ := h'
    rw [taskIs_fun a1 b1, usize_eq (a2.trans b2.symm), joinIs_fun a3 b3]
  · obtain ⟨ts, ms, a1, a2, a3, a4⟩ := h; obtain ⟨ts', ms', b1, b2, b3, b4⟩ := h'
    rw [slice_eq (a1.trans b1.symm), slice_eq (a2.trans b2.symm)] at a3
    rw [a4, b4]
    have := a3.symm.trans b3
    rw [Result.ok.injEq] at this
    rw [this]

omit X in
theorem vec_deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

def KeyFits (q : RefRuns.QM) : Prop := (Host.ek X.toTables q.host).length ≤ Usize.max

theorem party_ref {p : Participant} {q : RefRuns.QM} (h : MTie p q) (hk : KeyFits q)
    (r : Committee) (hr : CommitteeFits (bytes r.val)) :
    Participant.party p r ⦃ o => o.map (·.val) = q.partyIn X.toTables (bytes r.val) ⦄ := by
  have hm : PartyIs X.toTables (Parts.DutyIs X) host.ChainDone.runOn p q := h
  unfold Participant.party host.Host.own_key
  rw [hm.host]
  have hk' : (Host.ek X.toTables q.host).length ≤ Usize.max := hk
  refine spec_bind (vec_spec _ hk') fun v hv => spec_mono (committee_party_spec hr _) fun o ho => ?_
  rw [ho, vec_deref_val, hv]; rfl

def DiskFits (q : RefRuns.QM) : Prop := ∀ a x, q.host.files a = some x → x.length ≤ Usize.max

omit X in
theorem theOne_some {α : Type} {p : α → Prop} {a : α} (h : theOne p = some a) : p a := by
  unfold theOne at h
  split at h
  · next e => cases h; exact e.choose_spec
  · cases h
omit X in
theorem spec_self {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) : m ⦃ y => m = ok y ∧ P y ⦄ := by
  obtain ⟨y, e, hy⟩ := spec_imp_exists h
  exact exists_imp_spec ⟨y, e, e, hy⟩

theorem owns_ref {p : Participant} {q : RefRuns.QM} (h : MTie p q) (hk : KeyFits q) {rec : KeyShare}
    {r : Saved} (hr : KeyShareIs X.toTables rec r) (fits : r.Fits) :
    Participant.owns p rec ⦃ b => b = true ↔ (match q.partyIn X.toTables r.committee with
      | some s => s = r.party | none => True) ⦄ := by
  unfold Participant.owns
  have hf : CommitteeFits (bytes rec.committee.val) := hr.committee ▸ fits.committee
  refine spec_bind (party_ref h hk rec.committee hf) fun o ho => ?_
  rw [hr.committee] at ho
  cases o with
  | none => rw [← ho]; exact (spec_ok _).2 (by simp)
  | some s =>
    rw [← ho]
    refine (spec_ok _).2 ?_
    simp only [Option.map_some, decide_eq_true_eq]
    rw [← hr.party]
    exact ⟨fun e => by rw [e], fun e => UScalar.eq_of_val_eq e⟩

theorem keyShare_ref {p : Participant} {q : RefRuns.QM} (h : MTie p q) (hk : KeyFits q) (hd : DiskFits q)
    (roster nm : Array U8 64#usize) :
    Participant.key_share p roster nm ⦃ o => Option.Rel (fun rec y => NeedIs (.Batch rec) (.batch y.1 y.2))
      o (q.keyShareOf X.toTables (bytes roster.val) (bytes nm.val)) ⦄ := by
  have hm : PartyIs X.toTables (Parts.DutyIs X) host.ChainDone.runOn p q := h
  unfold Participant.key_share Participant.read_key_share host.Host.read PartyQ.keyShareOf
  rw [hm.host]
  have e : digOf (bytes roster.val) = _root_.Rust.fixed 64 roster.val := rfl
  rw [e]
  cases hf : q.host.files (_root_.Rust.fixed 64 roster.val) with
  | none => simp [bind_tc_ok, Code.branch_none, Code.from_residual_eq]
  | some x =>
    simp only [bind_tc_ok, bind_assoc_eq]
    refine spec_bind (vec_spec x (hd _ _ hf)) fun v hv => ?_
    simp only [bind_tc_ok, Code.branch_some, secret.Secret.Insts.CoreOpsDerefDeref.deref]
    refine spec_bind (spec_self (keyShare_read_spec nm (alloc.vec.Vec.deref v))) fun o ⟨eo, ho⟩ => ?_
    rw [vec_deref_val, hv] at ho
    cases o with
    | none =>
      have hs : savedIn X.toTables (bytes nm.val) x = none := by
        generalize savedIn X.toTables (bytes nm.val) x = w at ho; cases ho; rfl
      rw [hs]
      simp [Code.branch_none, Code.from_residual_eq]
    | some rec =>
      obtain ⟨r, hsr, hrr⟩ : ∃ r, savedIn X.toTables (bytes nm.val) x = some r ∧ KeyShareIs X.toTables rec r := by
        generalize hw : savedIn X.toTables (bytes nm.val) x = w at ho
        cases ho with | some e => exact ⟨_, rfl, e⟩
      obtain ⟨fits, -, hcalled, -⟩ := theOne_some hsr
      have hrec : NeedIs (.Batch rec) (.batch r x) := by
        have e : arr 64#usize (digOf r.called) = nm := by
          rw [hcalled]
          exact Aeneas.Std.Array.ext _ _ (by
            show unbytes (List.ofFn (_root_.Rust.fixed 64 nm.val)) = nm.val
            rw [ofFn_fixed 64 nm.val nm.property, unbytes_bytes])
        refine ⟨hrr, ⟨alloc.vec.Vec.deref v, ?_, ?_⟩, fits⟩
        · show bytes (alloc.vec.Vec.deref v).val = x; rw [vec_deref_val, hv]
        · rw [e]; exact eo
      rw [hsr]
      simp only [Code.branch_some, bind_tc_ok]
      refine spec_bind (owns_ref h hk hrr fits) fun b hb => ?_
      cases hs : PartyQ.partyIn X.toTables q r.committee with
      | none =>
        rw [hs] at hb
        have : b = true := hb.2 trivial
        subst this
        exact (spec_ok _).2 (.some hrec)
      | some st =>
        rw [hs] at hb
        by_cases e : st = r.party
        · have : b = true := hb.2 e
          subst this
          simp only [e, if_true]
          exact (spec_ok _).2 (.some hrec)
        · have : b = false := by cases b <;> simp_all
          subst this
          simp only [e, if_false]
          exact (spec_ok _).2 .none

omit X in
theorem u64_sat (a : U64) : (core.num.U64.saturating_sub a 1#u64).val = a.val - 1 := by
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub]
  show (BitVec.ofNat 64 (max 0 (a.val - 1))).toNat = a.val - 1
  rw [Nat.zero_max, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (by have := a.hBounds; simpa using this))

theorem spend_ref {p : Participant} {q : RefRuns.QM} (h : MTie p q)
    (t : task.Task) (new : Bool) :
    Participant.spend p t new ⦃ p' => MTie p' (q.spend (asked t) new) ∧ p'.waiting = p.waiting ⦄ := by
  have hm : PartyIs X.toTables (Parts.DutyIs X) host.ChainDone.runOn p q := h
  unfold Participant.spend PartyQ.spend
  cases hk : t.kind
  · have e : (asked t).kind = 1 := by simp [asked, kindNo, hk]
    simp only [e, if_true, Std.lift, bind_tc_ok, spec_ok]
    exact ⟨{ hm with keyGens := by rw [u64_sat, hm.keyGens] }, trivial⟩
  · have e : (asked t).kind = 2 := by simp [asked, kindNo, hk]
    simp only [e, spec_ok]
    exact ⟨hm, trivial⟩
  · have e : (asked t).kind = 3 := by simp [asked, kindNo, hk]
    simp only [e]
    exact spec_bind (approvals_spend_spec hm.approvals t new) fun a ha => (spec_ok _).2 ⟨{ hm with approvals := ha }, rfl⟩
  · have e : (asked t).kind = 4 := by simp [asked, kindNo, hk]
    simp only [e, spec_ok]
    exact ⟨hm, trivial⟩

def dutyOfNeed (t : task.Task) (place : Usize) : Need → runs.Duty
  | .Key r => .Key t place r
  | .Batch r => .Batch t place r
  | .Reshare r n => .Reshare t place r n
  | .Join j => .Join t place j

theorem build_duty {t : task.Task} {b : Bytes} (ht : Parts.TaskIs b t) (place : Usize) {need : Need}
    {nq : NeedQ} (hn : NeedIs need nq) :
    Parts.DutyIs X (dutyOf (B := batch.Ready) (W := Signing) b place.val nq) (dutyOfNeed t place need) := by
  cases need <;> cases nq <;> simp only [NeedIs] at hn <;> simp only [dutyOf, dutyOfNeed, Parts.DutyIs]
  · exact ⟨ht, trivial, hn⟩
  · exact ⟨ht, trivial, hn.2.1⟩
  · exact ⟨ht, trivial, hn.2.1, hn.2.2.2.1⟩
  · exact ⟨ht, trivial, hn⟩

theorem dutyFun : RefRuns.DutyFun X := fun _ _ _ h h' => by rw [dutyIs_functional h h']
end Refine.MoulinMajorityFull.Ref
