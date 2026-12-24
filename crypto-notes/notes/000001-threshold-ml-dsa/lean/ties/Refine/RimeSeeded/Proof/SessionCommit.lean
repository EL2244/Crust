import Refine.RimeSeeded.Proof.SessionGroup
import Refine.RimeSeeded.Proof.SessionRead
/-! # session.rs: Offer and Commit -/
noncomputable section
namespace Rime.Tie.Seeded.Signing
attribute [local instance] flagsForm
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime
open Rime.Encoding hiding entryBytes publicBytes
open Rime.Estimates.Masked (Wraps Req Session Flagged Link Values)
variable [X : rime.Ext] {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} {O : Oracles (ρ := ρ.toRow) φ κ}
variable {x : session.Signer} {g : Group (G φ κ)} {a : Held (G φ κ)}

omit X in
theorem owns_spec (h : Ready O x g a) (o : session.Owner) : session.Signer.owns x o ⦃ r => r = true ↔ Owns g a o ⦄ := by
  unfold session.Signer.owns
  simp only [lift, bind_tc_ok]
  refine spec_bind (same_spec _ _) fun b hb => (spec_ok _).2 ?_
  have := h.party
  simp only [hb, to_slice_val, dig_inj, h.keyed.gid, Owns, IsParty, Bool.and_eq_true, decide_eq_true_eq, UScalar.eq_equiv] at this ⊢
  rw [this]
omit X in
theorem under_spec (h : Ready O x g a) (k : Array U8 64#usize) (o : session.Owner) :
    session.Signer.serves x k o ⦃ r => r = true ↔ dig k = g.gid ∧ Owns g a o ⦄ := by
  unfold session.Signer.serves
  simp only [lift, bind_tc_ok]
  refine spec_bind (same_spec _ _) fun b hb => spec_bind (owns_spec h o) fun c hc => (spec_ok _).2 ?_
  rw [Bool.and_eq_true, hc, hb, decide_eq_true_eq, to_slice_val, to_slice_val, dig_inj, h.keyed.gid]
omit X in
theorem not_owns {o : session.Owner} (h : Foreign o g a) : ¬ Owns g a o := fun c => h.elim (· c.1) (· c.2)
omit X in
theorem not_serves {k} {o : session.Owner} (h : dig k ≠ g.gid ∨ Foreign o g a) : ¬ (dig k = g.gid ∧ Owns g a o) :=
  fun c => h.elim (· c.1) (not_owns · c.2)
theorem offer_spec (hX : Computes φ O) (h : Ready O x g a) (fresh : Array U8 48#usize) : session.Signer.offer x fresh
    ⦃ z => bytes z.2.val = (hs O (.handle (seed fresh))).bytes ∧ IsOffer g a z.1 (hs O (.handle (seed fresh))) ⦄ := by
  have := big
  unfold session.Signer.offer session.Signer.owner
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_frame "handle" h.keyed.row _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp; omega)) fun f ⟨a1, _⟩ => ?_
  refine spec_bind (public_frame hX a1 _) fun hd e => spec_bind (to_vec_spec _) fun v hv => (spec_ok _).2 ?_
  rw [to_slice_val, ← seed_bytes] at e
  exact ⟨by rw [hv, to_slice_val]; exact e, ⟨h.keyed.gid, h.party⟩, dig_of e⟩
omit X in
theorem listed_spec (h : Ready O x g a) (q : session.CommitRequest) (hq : q.bound = true → q.handles.val.length = 64 * ρ.t) :
    session.Signer.listed x q ⦃ r => q.bound = false → r = true ⦄ := by
  have := big; have := sizes ρ h.keyed.row.mem
  unfold session.Signer.listed
  split_ifs with c
  swap; · exact (spec_ok _).2 fun _ => rfl
  refine spec_mono (P₀ := fun _ => True) ?_ fun _ _ e => by rw [c] at e; cases e
  step as ⟨i, hi⟩
  have := ones_le q.s.val (x.share.i.val - 1)
  have hp := h.party; have := a.i.isLt
  step as ⟨p, hp'⟩
  · unfold IsParty at hp; scalar_tac
  refine spec_bind (quorum_model h.keyed.row.n (by omega) h.party) fun b hb => ?_
  split_ifs with d
  swap; · simp
  obtain ⟨S, s1, s2, s3⟩ := hb.1 d
  have := rank_lt s3
  rw [s1, hp, Nat.add_sub_cancel, ones_rank] at hi
  have := hq c; have := h.keyed.row.t
  step as ⟨j, hj⟩
  step as ⟨s, _⟩
  simp only [lift, bind_tc_ok]
  exact spec_mono (same_spec _ _) fun _ _ => trivial
omit X in
theorem fits_spec (h : Ready O x g a) (o : session.Offer) (q : session.CommitRequest)
    (hq : q.bound = true → q.handles.val.length = 64 * ρ.t) :
    session.Signer.fits x o q ⦃ r => r = true ↔ dig q.hd = dig o.hd ∧ Owns g a o.owner ∧ q.bound = false ⦄ := by
  unfold session.Signer.fits session.Signer.takes
  simp only [form_at h.keyed.row, masked_masked, masked_flags, shaped_at h.keyed.row, LawfulMonad.bind_assoc, Bool.false_eq_true, decide_false, Bool.not_false, Bool.and_true, lift, bind_tc_ok, ne_eq, decide_not, Bool.not_or_self]
  refine spec_bind (same_spec _ _) fun b hb => spec_bind (owns_spec h _) fun b1 h1 =>
    spec_bind (listed_spec h q hq) fun b2 h2 => (spec_ok _).2 ?_
  simp only [hb, to_slice_val, dig_inj, h.keyed.row.bound, Bool.and_eq_true, decide_eq_true_eq, h1, Bool.or_false, and_true, and_assoc,
    Bool.not_false, Bool.false_eq_true, not_false_eq_true, Bool.and_true, Bool.or_true]
  exact and_congr_right fun _ => and_congr_right fun _ => ⟨fun c => c.2.symm, fun c => ⟨h2 c, c.symm⟩⟩
theorem token_spec (hX : Computes φ O) (h : Ready O x g a) (q : session.CommitRequest) (hq : q.bound = false) (fresh : Array U8 48#usize) :
    session.Signer.commit_token x q fresh ⦃ r => dig r = hs O (.token g.gid a.i (dig q.hd) (key q.salt)) ⦄ := by
  have := big
  unfold session.Signer.commit_token
  simp only [lift, bind_tc_ok, hq, Bool.false_eq_true, if_false]
  refine spec_bind (h_frame "token" h.keyed.row _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp; omega)) fun f ⟨a1, l1⟩ => ?_
  refine spec_bind (word_frame a1 _ (by simp at l1; omega)) fun f ⟨a2, l2⟩ => ?_
  refine spec_bind (part_frame a2 _ (by simp at l1 ⊢; omega)) fun f ⟨a3, l3⟩ => ?_
  refine spec_bind (part_frame a3 _ (by simp at l1 l3 ⊢; omega)) fun f ⟨a4, _⟩ => ?_
  refine spec_mono (public_frame hX a4 _) fun r hr => dig_of ?_
  rw [hr, to_slice_val, to_slice_val, to_slice_val, ← dig_bytes, ← dig_bytes, ← key_bytes, h.keyed.gid, h.party]
  rfl
omit X in
theorem cast16 {k : Usize} (h : k.val < 512) : (UScalar.cast .U16 k).val = k.val := by scalar_tac
theorem nonce_spec (hX : Computes φ O) (h : Ready O x g a) (tk : Array U8 64#usize) (k : Usize) (hk : k.val < ρ.K)
    (highs : alloc.vec.Vec Poly) (hl : highs.val.length + 6 ≤ Usize.max) : session.Signer.nonce x tk k highs ⦃ z =>
      let y := nonceAt O a (dig tk) ⟨k.val, hk⟩
      z.1.2 = y.isSome ∧ IsPair (2 ^ 21) z.1.1 (y.getD 0) ∧ ∃ v, z.2.val = highs.val ++ v ∧ v.length = 6 ∧
        ∀ i : Fin (6 * 256), coef v i = (Estimates.encodeHigh (Common.image g.A (y.getD 0)) i).val ⦄ := by
  have := big; have := sizes ρ h.keyed.row.mem
  obtain ⟨s, hs, hs'⟩ := h.keyed.nonce
  unfold session.Signer.nonce
  simp only [lift, bind_tc_ok]
  refine spec_bind (h_frame "nonce" h.keyed.row _ (by decide) (by decide)) fun f ⟨a0, l0⟩ => ?_
  refine spec_bind (part_frame a0 _ (by simp; omega)) fun f ⟨a1, l1⟩ => ?_
  refine spec_bind (word_frame a1 _ (by simp at l1; omega)) fun f ⟨a2, _⟩ => ?_
  refine spec_bind (public_frame hX a2 _) fun lab e => ?_
  rw [to_slice_val, ← dig_bytes tk, cast16 (by omega)] at e
  have e' : dig lab = Seeded.hs O (.nonce (dig tk) ⟨k.val, hk⟩) := dig_of e
  step as ⟨s', e2⟩
  obtain rfl : s' = s := by simpa [hs] using e2
  refine spec_bind (gaussian_spec hX h.keyed.row.level hs' _ _ lab) ?_
  rintro ⟨y, good⟩ ⟨g1, g2⟩
  rw [h.root, e', show frame.NONCE.val = 2 by unfold frame.NONCE; rfl] at g1 g2
  exact spec_bind (put_highs_spec h.keyed y g2 highs hl) fun r hr => (spec_ok _).2 ⟨g1, g2, hr⟩
/-- The cells of the first m attempts. -/
def Highs (g : Group (G φ κ)) (y : Fin ρ.K → Option Pair) (m : ℕ) (v : List Poly) : Prop := v.length = 6 * m ∧
  ∀ k : Fin ρ.K, k.val < m → ∀ i : Fin (6 * 256), coef v (1536 * k + i) = (Estimates.encodeHigh (Common.image g.A ((y k).getD 0)) i).val
theorem nonces_spec (hX : Computes φ O) (h : Ready O x g a) (tk : Array U8 64#usize) (n : Usize) (hn : n.val = ρ.K)
    (highs : alloc.vec.Vec Poly) (hl : highs.val = []) : session.Signer.nonces x tk n highs ⦃ z =>
      AreNonces z.1.1.val (nonceAt O a (dig tk)) ∧ (z.1.2 = true ↔ ∀ k, (nonceAt O a (dig tk) k).isSome) ∧
        Highs g (nonceAt O a (dig tk)) ρ.K z.2.val ⦄ := by
  have := big; have := sizes ρ h.keyed.row.mem
  unfold session.Signer.nonces session.Signer.nonces_loop
  let I (m : ℕ) (s : alloc.vec.Vec Poly × alloc.vec.Vec arith.Pair × Bool) : Prop := Highs g (nonceAt O a (dig tk)) m s.1.val ∧
    s.2.1.val.length = m ∧ (∀ k : Fin ρ.K, k.val < m → ∃ y, s.2.1.val[k.val]? = some y ∧ IsPair (2 ^ 21) y ((nonceAt O a (dig tk) k).getD 0)) ∧
    (s.2.2 = true ↔ ∀ k : Fin ρ.K, k.val < m → (nonceAt O a (dig tk) k).isSome)
  refine spec_bind (index_loop _ I (I ρ.K) _ _ _ (by simp) ⟨⟨by simp [hl], by simp⟩, by simp, by simp, by simp⟩ ?_ ?_) ?_
  · rintro m it it' ⟨hi, all, good⟩ hm e ⟨⟨h1, h2⟩, h3, h4, h5⟩
    have hmK : m.val < ρ.K := by omega
    dsimp only at h1 h2 h3 h4 h5
    unfold session.Signer.nonces_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (nonce_spec hX h tk m hmK hi (by omega)) ?_
    rintro ⟨⟨y, drawn⟩, hi'⟩ ⟨g1, g2, v, g3, g4, g5⟩
    dsimp only at g1 g2 g3 ⊢
    step as ⟨all', ha⟩
    refine ⟨_, rfl, ⟨by simp [g3, h1, g4]; omega, fun k hk i => ?_⟩, by simp [ha, h3], fun k hk => ?_, ?_⟩
    · have := i.isLt
      dsimp only
      rw [g3, coef_append, h1]
      split_ifs with c
      · exact h2 k (by omega) i
      · obtain rfl : k = ⟨m.val, hmK⟩ := Fin.ext (by dsimp only; omega)
        rw [← g5]; congr 1; dsimp only; omega
    · dsimp only
      rw [ha]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | c
      · rw [List.getElem?_append_left (by omega)]; exact h4 k c
      · obtain rfl : k = ⟨m.val, hmK⟩ := Fin.ext c
        exact ⟨y, by simp [h3], g2⟩
    · dsimp only
      rw [Bool.and_eq_true, h5, g1]
      refine ⟨fun ⟨u, w⟩ k hk => ?_, fun u => ⟨fun k hk => u k (by omega), u _ (by simp)⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | c
      · exact u k c
      · obtain rfl : k = ⟨m.val, hmK⟩ := Fin.ext c
        exact w
  · rintro it it' ⟨hi, all, good⟩ e hI
    unfold session.Signer.nonces_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ hI⟩
  · rintro ⟨hi, all, good⟩ ⟨h1, h3, h4, h5⟩
    exact (spec_ok _).2 ⟨⟨h3, fun k => h4 k k.isLt⟩, h5.trans ⟨fun u k => u k k.isLt, fun u k _ => u k⟩, h1⟩
theorem put_wraps (out : alloc.vec.Vec U8) (v : Slice Poly) {K : ℕ} (w : Fin K → Wrap 1) (hl : v.val.length = 6 * K)
    (h : ∀ (k : Fin K) (i : Fin (6 * 256)), (coef v.val (1536 * k + i) % 2 ^ 10).toNat = (w k i).val)
    (hr : out.val.length + 1920 * K ≤ Usize.max) : pack.put out v 10#u32 ⦃ r => bytes r.val = bytes out.val ++ wraps w ⦄ :=
  spec_mono (pack_put_spec out v 10#u32 (by simp) (by simp [hl]; omega)) fun _ e => by
    have := bitPack_wraps w (fun i => (coef v.val i % 2 ^ 10).toNat) h (n := v.length * 256) (by simp [hl]; ring)
    simp only [show (10#u32).val = 10 from rfl] at e
    rw [e, this]
theorem padded_spec (hX : Computes φ O) (h : Ready O x g a) (sd : Slice U8) {s : Seed} (hs' : bytes sd.val = s.bytes)
    (highs : Slice Poly) {y : Fin ρ.K → Option Pair} (hh : Highs g y ρ.K highs.val) : session.Signer.padded x sd highs ⦃ z =>
      dig z.1 = (hs O (.commit g.gid a.i s)).1 ∧ bytes z.2.val = bytes z.1.val ++
        wraps fun k => (Estimates.encodeHigh (Common.image g.A ((y k).getD 0))).wrap + (hs O (.commit g.gid a.i s)).2 k ⦄ := by
  have := big; have := sizes ρ h.keyed.row.mem; have hl := hh.1
  unfold session.Signer.padded
  simp only [bits_at h.keyed.row, lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (opened_spec hX h.keyed h.party sd hs') fun st e => ?_
  have ls := of_bytes e
  rw [first_length] at ls
  step as ⟨c, hc, hc'⟩
  refine spec_bind (pack_take_spec c 10#u32 _ (by simp) (by simp [hc, hl, ls]; omega)) fun v ⟨v1, v2, _⟩ => ?_
  refine spec_bind (wiped_spec _ _) fun sw e' => ?_
  subst e'
  refine spec_bind (pack_add_wrapped_spec _ highs sw.slice 10#u32 (by simp) (by simpa using (show sw.slice.val.length = _ from v1).symm)) fun s2 ⟨w1, w2⟩ => ?_
  simp only [Array.to_slice_mut]
  step as ⟨s4, d1, d2⟩
  step as ⟨s5, e5⟩
  generalize hb : Array.from_slice _ s5 = cm0
  have cm : cm0.val = st.val.take 64 := by rw [← hb, e5, Array.from_slice_val _ _ (by scalar_tac), d1]; rfl
  refine spec_bind (to_vec_spec _) fun out ho => ?_
  have l2 : s2.val.length = 6 * ρ.K := by simp only [Slice.length] at w1; rw [w1]; exact v1.trans (by simp [hl])
  refine spec_bind (put_wraps out _ (fun k => (Estimates.encodeHigh (Common.image g.A ((y k).getD 0))).wrap + (hs O (.commit g.gid a.i s)).2 k)
    (by simpa using l2) (fun k i => ?_) (by simp [ho]; omega)) fun r hr => (spec_ok _).2 ⟨dig_of ?_, by rw [hr, ho, to_slice_val]⟩
  swap; · rw [cm, bytes_take, e]; exact cut_take _ (by omega)
  · rw [deref_val, vec_mk_val]
    have hi := i.isLt; have : 1536 * (k.val + 1) ≤ 1536 * ρ.K := Nat.mul_le_mul_left _ k.isLt
    rw [w2 _ (by simp only [Slice.length] at w1 ⊢; rw [← w1, l2]; omega), show (sw.slice).val = sw.val from rfl,
      v2 _ (by simp [hl]; omega), hh.2 k k.isLt i, hc, bytes_drop, e, field_drop, show 1536 * k.val + i.val = 8 * (192 * k) + i by ring,
      field_shift, show 64 + 0 + (10#u32).val * (192 * k.val) = 64 + 1920 * k by simp; ring, first]
    simp only [show (10#u32).val = 10 from rfl]
    rw [field_first _ k i, Pi.add_apply, ZMod.val_add, High.wrap, ZMod.val_natCast, Int.emod_emod_of_dvd _ (dvd_refl _)]
    exact (fun p u : ℕ => show ((p + 1 * u : ℤ) % 2 ^ 10).toNat = (u % 2 ^ bits 1 + p) % 2 ^ bits 1 by rw [bits_one]; omega) _ _
omit X in
theorem block_cut {b : Array U8 136#usize} {z : Block} (h : fixed 136 b.val = z) {n : ℕ} (hn : n ≤ 136) {l : List U8}
    (hl : l = (b.val.drop 0).take n) : fixed n l = z.cut 0 n := by
  funext i
  have := i.isLt
  rw [← h, hl, Block.cut, Rust.fixed, Rust.fixed, fix, fix, List.drop_zero, bytes_take, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt this, Fin.val_ofNat, zero_add, Nat.mod_eq_of_lt (by omega)]
omit X in
theorem full_spec {N : Usize} (a : Array U8 N) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFullSlice U8)) a () ⦃ s => s.val = a.val ⦄ := by
  simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice,
    core.slice.index.SliceIndexRangeFullSlice.index]
open Classical in
/-- Commit on all bytes. -/
theorem commit_spec (hX : Computes φ O) (h : Ready O x g a) (o : session.Offer) (b : Slice U8) (fresh : Array U8 48#usize) :
    session.Signer.commit x o b fresh ⦃ r =>
      (b.length ≠ 96 → Refuses r (if b.length = 98 + 64 * ρ.t then .refused else .malformed)) ∧
      ∀ (hd : Dig) (salt : Key), bytes b.val = hd.bytes ++ salt.bytes → if IsOffer g a o hd then
        let v := valuesAt O g a hd salt; let hd' : Dig := hs O (.handle (seed fresh))
        if ∀ k, (v.nonce k).isSome then Gives r fun z => bytes z.2.2.val = commitBytes (v.commit, paddedAt g v, hd') ∧
          IsOffer g a z.2.1 hd' ∧ IsCommitted g a z.1 hd v else Refuses r .nobody
      else Refuses r .refused ⦄ := by
  have := big; have := sizes ρ h.keyed.row.mem; have ht := h.keyed.row.t
  unfold session.Signer.commit
  refine spec_bind (read_commit_spec _ b) ?_
  rintro _ (⟨q, rfl, q1, q2, q3⟩ | ⟨q, rfl, q1, q2, q3⟩ | ⟨rfl, c1, c2⟩)
  rotate_left
  · refine try_ok _ _ (spec_bind (fits_spec h o q fun _ => ht ▸ q2) fun f hf => ?_)
    rw [if_neg (by simp [hf, q1])]
    refine (spec_ok _).2 ⟨fun _ => ⟨_, rfl, by rw [if_pos (ht ▸ q3)]; rfl⟩, fun hd salt e => ?_⟩
    have := of_bytes e; simp at this q3; omega
  · refine try_err _ _ ?_
    simp only [residual]
    refine (spec_ok _).2 ⟨fun _ => ⟨_, rfl, by rw [if_neg (ht ▸ c2)]; rfl⟩, fun hd salt e => ?_⟩
    have := of_bytes e; simp at this c1; omega
  have lb : b.length = 96 := by have := of_bytes q3; simpa using this
  have split : ∀ (hd : Dig) (salt : Key), bytes b.val = hd.bytes ++ salt.bytes → dig q.hd = hd ∧ key q.salt = salt := fun hd salt e => by
    have := List.append_inj (q3.symm.trans e) (by simp)
    exact ⟨dig_of this.1, inj_B.1 ((key_bytes _).trans this.2)⟩
  refine try_ok _ _ (spec_bind (fits_spec h o q fun c => by rw [q1] at c; cases c) fun f hf => spec_ite (fun c => ?_) fun c => ?_)
  swap
  · refine (spec_ok _).2 ⟨fun c => absurd lb c, fun hd salt e => ?_⟩
    rw [if_neg fun d => c (hf.2 ⟨(split _ _ e).1.trans d.2.symm, d.1, q1⟩)]
    exact ⟨_, rfl, rfl⟩
  obtain ⟨f1, f2, -⟩ := hf.1 c
  have hK := h.keyed.row.attempts; have h6 := h.keyed.row.level.k
  refine spec_bind (token_spec hX h q q1 fresh) fun tk e0 => ?_
  step as ⟨n, hn⟩
  refine spec_bind (wiped_spec _ _) fun hi e1 => ?_
  refine spec_bind (nonces_spec hX h tk _ hK hi (by rw [e1]; rfl)) ?_
  rintro ⟨⟨ns, good⟩, hi'⟩ ⟨n1, n2, n3⟩
  dsimp only at n1 n2 n3
  rw [e0, show nonceAt O a (hs O (.token g.gid a.i (dig q.hd) (key q.salt))) = (valuesAt O g a (dig q.hd) (key q.salt)).nonce by simp only [valuesAt]]
    at n1 n2 n3
  refine spec_bind (ct.open_spec _ _) fun good' e' => ?_
  subst e'
  refine spec_ite (fun d => ?_) fun d => ?_
  swap
  · refine (spec_ok _).2 ⟨fun c => absurd lb c, fun hd salt e => ?_⟩
    obtain ⟨rfl, rfl⟩ := split _ _ e
    rw [if_pos ⟨f2, f1.symm⟩]
    rw [if_neg fun u => d (n2.2 u)]
    exact ⟨_, rfl, rfl⟩
  refine spec_bind (hX.f _ _ _ _ tk (by simp) (by simp)) fun w hw => ?_
  have lw : w.val.length = 1 := by simpa using congrArg List.length hw
  step as ⟨blk, hb⟩
  have eb : fixed 136 blk.val = φ.F a.rootKey 4 2 (dig tk) := by
    have := congrArg (·[0]?) hw
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show 0 < w.val.length by omega), Option.map_some] at this
    rw [hb, ← h.root, ← show frame.TAG.val = 4 by unfold frame.TAG; rfl]
    simpa using this
  simp only [lift, bind_tc_ok]
  refine spec_bind (cut_spec _ _ _ (by simp)) fun sd hsd => ?_
  have es : seed sd = (valuesAt O g a (dig q.hd) (key q.salt)).sd := by rw [seed, block_cut eb (by simp) (by simpa using hsd), e0]; rfl
  refine spec_bind (full_spec sd) fun s1 e2 => ?_
  refine spec_bind (padded_spec hX h s1 (s := seed sd) (by rw [e2, seed_bytes]) _ (by simpa using n3)) ?_
  rintro ⟨cm, out⟩ ⟨p1, p2⟩
  refine spec_bind (offer_spec hX h fresh) ?_
  rintro ⟨next, hd'⟩ ⟨o1, o2⟩
  dsimp only at p1 p2 o1 o2 ⊢
  have l1 := of_bytes p2; have l2 := of_bytes o1
  step as ⟨out1, e3⟩
  · simp at l1 l2 ⊢; omega
  refine ⟨fun c => absurd lb c, fun hd salt e => ?_⟩
  obtain ⟨rfl, rfl⟩ := split _ _ e
  rw [if_pos ⟨f2, f1.symm⟩]
  rw [es] at p1 p2
  rw [if_pos (n2.1 d)]
  refine ⟨_, rfl, ?_, o2, f2, rfl, q2, e0, n1, es, p1⟩
  rw [e3, bytes_append, p2, deref_val, o1, ← dig_bytes cm, p1]; rfl
end Rime.Tie.Seeded.Signing
