import Refine.RimeSeeded.Proof.SessionCommit
/-! # session.rs: Reveal -/
noncomputable section
namespace Rime.Tie.Seeded.Signing
attribute [local instance] flagsForm
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime
open Rime.Encoding hiding entryBytes publicBytes
open Rime.Estimates.Masked (Wraps Req Session Flagged Link Values)
variable [X : rime.Ext] {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} {O : Oracles (ρ := ρ.toRow) φ κ}
variable {x : session.Signer} {g : Group (G φ κ)} {a : Held (G φ κ)}

section
omit X
theorem le16_inj {s t : ℕ} (hs : s < 2 ^ 16) (ht : t < 2 ^ 16) (h : le16 s = le16 t) : s = t := by
  have := congrArg Rust.number h
  rwa [le16_eq, le16_eq, number_le, number_le, Nat.mod_eq_of_lt (b := 256 ^ 2) hs, Nat.mod_eq_of_lt (b := 256 ^ 2) ht] at this
theorem Parts.inj {b hd cms sum ctx msg hd' cms' sum' ctx' msg' : Bytes} {s s' : ℕ} (h : Parts ρ b hd s cms sum ctx msg)
    (h' : Parts ρ b hd' s' cms' sum' ctx' msg') : hd = hd' ∧ le16 s = le16 s' ∧ cms = cms' ∧ sum = sum' ∧ ctx = ctx' ∧ msg = msg' := by
  obtain ⟨a1, a2, a3, a4, e⟩ := h
  obtain ⟨b1, b2, b3, b4, e'⟩ := h'
  rw [e'] at e
  simp only [List.append_assoc, List.cons_append] at e
  obtain ⟨c1, e⟩ := List.append_inj e (by omega)
  obtain ⟨c2, e⟩ := List.append_inj e rfl
  obtain ⟨c3, e⟩ := List.append_inj e (by omega)
  obtain ⟨c4, e⟩ := List.append_inj e (by omega)
  obtain ⟨c5, e⟩ := List.cons.inj e
  have := congrArg Fin.val c5
  simp only [Fin.val_ofNat, Nat.mod_eq_of_lt a4, Nat.mod_eq_of_lt b4] at this
  obtain ⟨c6, c7⟩ := List.append_inj e this
  exact ⟨c1.symm, c2.symm, c3.symm, c4.symm, c6.symm, c7.symm⟩
theorem members_length (S : SignerSet (G φ κ)) (d : Fin ρ.n → Dig) : (members S.1 (d ·)).length = 64 * ρ.t := by
  rw [members_eq, row_length, listOf_length, S.2]
theorem members_slot {S : Finset (Fin ρ.n)} (d : Fin ρ.n → Dig) {i : Fin ρ.n} (h : i ∈ S) :
    ((members S (d ·)).drop (64 * rank S i)).take 64 = (d i).bytes := by rw [members_eq, row_slot _ _ (listOf_rank h)]
theorem parts_of {i : Fin ρ.n} {b : Bytes} {hd S cms sum ctx msg} (h : IsReveal (φ := φ) (κ := κ) i b (.reveal hd S cms sum ctx msg)) :
    Parts ρ b hd.bytes (setNo S.1) (members S.1 (cms ·)) (wraps sum) ctx msg :=
  ⟨length_B _, members_length S cms, wraps_length _, h.2.1, h.2.2⟩
theorem names_spec (h : Ready O x g a) (c : session.Committed) (hd : Array U8 64#usize) (s : U16) : session.Signer.names x c hd s
    ⦃ r => r = true ↔ dig hd = dig c.hd ∧ Owns g a c.owner ∧ (c.handles.val = [] ∨ s.val = c.s.val) ⦄ := by
  unfold session.Signer.names
  simp only [lift, bind_tc_ok]
  refine spec_bind (same_spec _ _) fun b hb => spec_bind (owns_spec h _) fun b1 h1 => ?_
  step as ⟨b2, h2⟩
  simp [hb, h1, h2, dig_inj, and_assoc, UScalar.eq_equiv]
end
/-- What a request that was read holds. -/
def Asks (q : session.Pending) (S : SignerSet (G φ κ)) (cms : Fin ρ.n → Dig) (sum : Wraps ρ) (ctx msg : Bytes) : Prop :=
  IsSet q.signers S.1 ∧ bytes q.cms.val = members S.1 (cms ·) ∧ bytes q.sum.val = wraps sum ∧ bytes q.ctx.val = ctx ∧
    bytes q.msg.val = msg ∧ 66 + ctx.length + msg.length ≤ Usize.max
theorem read_reveal_spec (h : Ready O x g a) (c : session.Committed) (b : Slice U8) : session.Signer.read_reveal x c b ⦃ r =>
    ((∀ y : Req ρ (world φ κ), ¬ IsReveal a.i (bytes b.val) y) → Refuses r .malformed) ∧
    ∀ hd S cms sum ctx msg, IsReveal (φ := φ) (κ := κ) a.i (bytes b.val) (.reveal hd S cms sum ctx msg) →
      if hd = dig c.hd ∧ Owns g a c.owner ∧ (c.handles.val = [] ∨ setNo S.1 = c.s.val) then
        if cms a.i = dig c.cm then Gives r fun q => q.c = c ∧ Asks q S cms sum ctx msg else Refuses r .coordinator
      else Refuses r .refused ⦄ := by
  have := big; have := sizes ρ h.keyed.row.mem; have ht := h.keyed.row.t
  unfold session.Signer.read_reveal
  refine spec_bind (read_pending_spec h.keyed.row c b) ?_
  rintro _ (⟨hd, q, rfl, rfl, P⟩ | ⟨rfl, P⟩)
  swap
  · refine try_err _ _ ?_
    simp only [residual]
    exact (spec_ok _).2 ⟨fun _ => ⟨_, rfl, rfl⟩, fun _ _ _ _ _ _ e => absurd (parts_of e) (P _ _ _ _ _ _)⟩
  have same : ∀ {hd' S cms sum ctx msg}, IsReveal (φ := φ) (κ := κ) a.i (bytes b.val) (.reveal hd' S cms sum ctx msg) →
      dig hd = hd' ∧ Asks q S cms sum ctx msg := fun {hd' S cms sum ctx msg} e => by
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := P.inj (parts_of e)
    have : setNo S.1 < 2 ^ 16 := (setNo_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) (by show ρ.n ≤ 16; omega))
    refine ⟨dig_of e1, le16_inj (by scalar_tac) this e2, e3, e4, e5, e6, ?_⟩
    have l := of_bytes P.2.2.2.2
    have := b.property
    rw [← e5, ← e6]; simp at l ⊢; omega
  refine try_ok _ _ (spec_bind (quorum_model h.keyed.row.n (by omega) h.party) fun u hu => spec_ite (fun c => ?_) fun c => ?_)
  swap
  · refine (spec_ok _).2 ⟨fun _ => ⟨_, rfl, rfl⟩, fun _ S _ _ _ _ e => absurd (hu.2 ⟨S.1, (same e).2.1, ht ▸ S.2, e.1⟩) c⟩
  obtain ⟨S, s1, s2, s3⟩ := hu.1 c
  have some : ¬ ∀ y : Req ρ (world φ κ), ¬ IsReveal a.i (bytes b.val) y := fun n => n
    (.reveal (dig hd) ⟨S, s2.trans ht⟩ (fun j => fix 64 ((bytes q.cms.val).drop (64 * (listOf S).idxOf j)))
      (fun k => (streamOf (bytes q.sum.val)).wrap 1 (1920 * k)) (bytes q.ctx.val) (bytes q.msg.val)) ⟨s3, P.2.2.2.1, by
    rw [revealBytes, members_eq S fun j => fix 64 ((bytes q.cms.val).drop (64 * (listOf S).idxOf j)), row_of _ (listOf_nodup S) _ (by rw [P.2.1, listOf_length, s2, ht]), wraps_of _ P.2.2.1, dig_bytes, ← s1]
    exact P.2.2.2.2⟩
  refine spec_bind (names_spec h q.c hd q.signers) fun v hv => spec_ite (fun d => ?_) fun d => ?_
  swap
  · refine (spec_ok _).2 ⟨fun n => absurd n some, fun _ S' _ _ _ _ e => ?_⟩
    obtain ⟨rfl, e1, -⟩ := same e
    rw [if_neg fun w => d (hv.2 (by rwa [e1]))]
    exact ⟨_, rfl, rfl⟩
  refine spec_bind (place_model s1 h.party) fun i hi => ?_
  have := rank_lt s3
  have lc : q.cms.val.length = 64 * ρ.t := by simpa using P.2.1
  step as ⟨p, hp⟩
  step as ⟨j, hj⟩
  step as ⟨s, hs, _⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (same_spec _ _) fun w hw => ?_
  have own : ∀ {hd' S' cms sum ctx msg}, IsReveal (φ := φ) (κ := κ) a.i (bytes b.val) (.reveal hd' S' cms sum ctx msg) →
      (w = true ↔ cms a.i = dig q.c.cm) := fun {hd' S' cms sum ctx msg} e => by
    obtain ⟨-, e1, e2, -⟩ := same e
    obtain rfl : S = S'.1 := setNo_injective (s1.symm.trans e1)
    rw [hw, decide_eq_true_eq, ← Rust.bytes_inj, ← inj_B, dig_bytes, to_slice_val, hs, List.slice, bytes_take, bytes_drop, e2, hp, hi,
      show j.val - 64 * rank S'.1 a.i = 64 by omega, members_slot cms s3]
  refine spec_ite (fun f => ?_) fun f => ?_ <;> refine (spec_ok _).2 ⟨fun n => absurd n some, fun _ S' _ _ _ _ e => ?_⟩ <;>
    obtain ⟨rfl, e1⟩ := same e <;> rw [if_pos (by rw [← e1.1]; exact hv.1 d)]
  · rw [if_pos ((own e).1 f)]; exact ⟨_, rfl, rfl, e1⟩
  · rw [if_neg fun u => f ((own e).2 u)]; exact ⟨_, rfl, rfl⟩
theorem session_id_spec (hX : Computes φ O) (h : Ready O x g a) (q : session.Pending) (hq : q.c.handles.val = []) {S cms sum ctx msg}
    (ha : Asks q S cms sum ctx msg) (mu : Array U8 64#usize) :
    session.Signer.session_id x q mu ⦃ r => dig r = hs O (.session g.gid (bytes mu.val) S (cms ·) sum) ⦄ := by
  have := big; have := sizes ρ h.keyed.row.mem
  have l3 := of_bytes ha.2.1; have l4 := of_bytes ha.2.2.1
  rw [members_length] at l3; rw [wraps_length] at l4
  unfold session.Signer.session_id
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_frame "session" h.keyed.row _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp; omega)) fun f ⟨a1, l1⟩ => ?_
  refine spec_bind (part_frame a1 _ (by simp at l1 ⊢; omega)) fun f ⟨a2, l2⟩ => ?_
  refine spec_bind (word_frame a2 _ (by simp at l1 l2; omega)) fun f ⟨a3, l3⟩ => ?_
  refine spec_bind (part_frame a3 _ (by simp at l1 l2 ⊢; omega)) fun f ⟨a4, l4⟩ => ?_
  refine spec_bind (part_frame a4 _ (by simp at l1 l2 l4 ⊢; omega)) fun f ⟨a5, _⟩ => ?_
  step as ⟨e, he⟩
  rw [if_pos (by simp [he, hq])]
  refine spec_mono (public_frame hX a5 _) fun r hr => dig_of ?_
  rw [hr, to_slice_val, to_slice_val, deref_val, deref_val, ← dig_bytes x.g.gid, h.keyed.gid, ha.1, ha.2.1, ha.2.2.1]
  rfl
omit X in
theorem approves_spec (s : U16) (c m : Slice U8) (s' : U16) (c' m' : Slice U8) :
    session.approves s c m s' c' m' ⦃ r => r = true ↔ s.val = s'.val ∧ bytes c.val = bytes c'.val ∧ bytes m.val = bytes m'.val ⦄ := by
  unfold session.approves
  refine spec_bind (same_spec _ _) fun u hu => spec_bind (same_spec _ _) fun w hw => (spec_ok _).2 ?_
  simp [hu, hw, and_assoc, UScalar.eq_equiv]
theorem reveal_spec (hX : Computes φ O) (h : Ready O x g a) (q : session.Pending) {v hd S cms sum ctx msg}
    (hq : IsPending g a q v (.reveal hd S cms sum ctx msg)) (k) (s : U16) (c m : Slice U8) : session.Signer.reveal x q k s c m ⦃ r =>
      if dig k ≠ g.gid ∨ ¬ Approves s c m S ctx msg then r = .Err .Refused else Gives r fun w =>
        bytes w.2.val = v.sd.bytes ∧ IsRevealed g a w.1 hd (v, sessionAt O g S cms sum ctx msg) ⦄ := by
  obtain ⟨cm, mem, st, e1, e2, rfl, rfl, hc, -, room⟩ := hq
  unfold session.Signer.reveal
  refine spec_bind (under_spec h k _) fun o ho => ?_
  refine spec_ite (fun d0 => ?_) fun d0 => (spec_ok _).2 (by rw [if_pos (.inl fun w => d0 (ho.2 ⟨w, cm.owner⟩))])
  refine spec_bind (approves_spec ..) fun u hu => ?_
  rw [deref_val, deref_val, st] at hu
  refine spec_ite (fun d => ?_) fun d => (spec_ok _).2 (by rw [if_pos (.inr (show ¬ Approves s c m S _ _ from fun w => d (hu.2 w)))])
  simp only [if_neg (not_or.2 ⟨not_not.2 (ho.1 d0).1, not_not.2 (show Approves s c m S _ _ from hu.1 d)⟩)]
  refine spec_bind (mu_spec hX h.keyed _ _ (by simpa using hc) (by simpa using room)) fun mu hm => ?_
  refine spec_bind (session_id_spec hX h q cm.plain ⟨st, e1, e2, rfl, rfl, room⟩ mu) fun id hid => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (to_vec_spec _) fun w hw => ?_
  step as ⟨e, he⟩
  rw [if_pos (by simp [he, cm.plain]), bind_tc_ok]
  refine spec_bind (ct.open_slice_spec _ _) fun _ _ => ?_
  rw [deref_val, deref_val] at hm
  exact (spec_ok _).2 ⟨_, rfl, by rw [hw, to_slice_val, ← seed_bytes, cm.sd], cm, mem, st, hm, by rw [hm] at hid; exact hid, e1, e2⟩
end Rime.Tie.Seeded.Signing
