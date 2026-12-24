import Refine.GyreHelped.Proof.SignRounds
import Refine.GyreHelped.Proof.HandOff
/-! # The signer -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

open Aeneas.Std.WP ControlFlow
attribute [-simp] List.ofFn_succ

variable [Wide] [X : Ext] {O : Oracles} {P : Setting} {p : key.Public} {x : sign.Signer} {s : Signer P}

theorem round1_spec (hX : Plays X O) (hp : IsPublic p P) (h : IsSigner O x s) (msg b : Slice U8) (hb : Small b.val) :
    x.round1 p msg b ⦃ r x' => Gives Sent r (s.round1 O (bytes msg.val) (bytes b.val)).1 ∧
      IsSigner O x' (s.round1 O (bytes msg.val) (bytes b.val)).2 ⦄ := by
  have bad : (∀ y, request1 y ≠ bytes b.val) → Gives Sent (.Err .Malformed) (s.round1 O (bytes msg.val) (bytes b.val)).1 ∧
      IsSigner O x (s.round1 O (bytes msg.val) (bytes b.val)).2 := fun t => by
    simp only [Signer.round1, read_none t]; exact ⟨rfl, h⟩
  have lb : (bytes b.val).length < 2 ^ 32 := by simpa [Small] using hb
  unfold sign.Signer.round1
  rw [h.key.serves hp, bind_tc_ok, if_pos rfl]
  step as ⟨r, hr⟩
  step with read_name_spec r hr as ⟨r1, r2, h1⟩
  rcases r1 with ⟨l, g, t⟩ | e
  swap
  · obtain ⟨rfl, no⟩ := h1
    simp only [branch_err, residual, bind_tc_ok, spec_ok]
    exact bad fun y t => no y.1 _ trivial (by rw [← t, request1, List.append_assoc])
  obtain ⟨n, b1, hn, -, e1, a1⟩ := h1
  simp only [branch_ok, bind_tc_ok]
  step as ⟨i, hi⟩
  have hi' : i.val = 2 ^ 32 - 1 := by
    have := usize_big
    rw [hi, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp [core.num.U32.MAX]; have := Wide.max; scalar_tac)]; rfl
  step with number_spec r2 i a1 as ⟨r3, r4, h3⟩
  rcases r3 with len | e
  swap
  · obtain ⟨rfl, no⟩ := h3
    simp only [branch_err, residual, bind_tc_ok, spec_ok]
    refine bad fun y t => ?_
    have ly : y.2.length < 2 ^ 32 := by rw [← t, request1] at lb; simp at lb; omega
    rw [e1, request1, List.append_assoc] at t
    exact no y.2.length y.2 ⟨by omega, ly⟩ (Name.bytes_append_inj t).2.symm
  obtain ⟨k, b2, rfl, ⟨-, hk⟩, rfl, a2⟩ := h3
  simp only [branch_ok, bind_tc_ok]
  have shape : ∀ y, request1 y = bytes b.val → y.2.length = len.val ∧ y.2 = b2 := fun y t => by
    have ly : y.2.length < 2 ^ 32 := by rw [← t, request1] at lb; simp at lb; omega
    rw [e1, request1, List.append_assoc] at t
    exact le4_append_inj ly hk (Name.bytes_append_inj t).2
  step with bytes_spec r4 len a2 (by omega) as ⟨r5, r6, h5⟩
  rcases r5 with named | e
  swap
  · obtain ⟨rfl, no⟩ := h5
    simp only [branch_err, residual, bind_tc_ok, spec_ok]
    exact bad fun y t => no y.2 [] (shape y t).1 (by simp [(shape y t).2])
  obtain ⟨m, b3, rfl, hm, rfl, a3⟩ := h5
  simp only [branch_ok, bind_tc_ok]
  step with end_spec r6 a3 as ⟨r7, h7⟩
  subst h7
  by_cases fin : b3 = []
  swap
  · simp only [if_neg fin, branch_err, residual, bind_tc_ok, spec_ok]
    refine bad fun y t => fin ?_
    obtain ⟨t1, t2⟩ := shape y t
    have := congrArg List.length t2
    simp only [id, List.length_append] at this hm
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst fin
  have got : read request1 (bytes b.val) = some (n, bytes named.val) := by
    have : bytes b.val = request1 (n, bytes named.val) := by rw [e1, request1, ← hm]; simp
    rw [this]; exact read_enc fun _ => request1_inj
  simp only [Signer.round1, got, if_true, branch_ok, bind_tc_ok]
  have ne : core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) named msg =
      ok (decide (named.val ≠ msg.val)) := by
    simp [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, slice_eq]
  rw [ne]
  simp only [bind_tc_ok, decide_eq_true_eq, ne_eq, bytes_inj]
  split_ifs with same
  swap
  · exact (spec_ok _).2 ⟨rfl, h⟩
  step with at_stage_signer h hn .Held as ⟨r8, h8⟩
  rcases r8 with j | e
  swap
  · obtain ⟨rfl, no⟩ := h8
    simp only [branch_err, residual, bind_tc_ok, spec_ok]
    split
    · rename_i t; exact absurd rfl (no _ t)
    · exact ⟨rfl, h⟩
  obtain ⟨ej, hj, ⟨a, st⟩, e8, rfl, tag, ha⟩ := h8
  obtain rfl : st = .held := by cases st <;> simp_all [Stage.tag]
  simp only [e8, branch_ok, bind_tc_ok]
  have sm : Small msg.val := by rw [← same]; simp only [bytes_length] at hm; simp only [Small]; omega
  step with first_link_spec hX l g t msg hn sm as ⟨d, hd⟩
  step as ⟨u, hu⟩
  step with at_e as ⟨i1, hi1⟩
  have := sizes
  have := usize_big
  step as ⟨i2, hi2⟩
  step with at_e as ⟨i3, hi3⟩
  subst hu
  have lv := ha.share.share.length
  rw [Share.flat_length] at lv
  step as ⟨v, hv, _⟩
  step with to_vec_words as ⟨w, hw⟩
  have hw' : Holds w.val (ofFn a.share.2.2.1) := by
    have := ha.share.share.slice 2816 308
    rw [flat_e] at this
    rw [hw, hv, hi3, hi2, hi1]; simpa [List.slice, sizes] using this
  step as ⟨u, hu⟩
  subst hu
  rw [clone_words]
  simp only [bind_tc_ok]
  step with padded_spec hX x x.attempts.val[j.val].share.signers.deref d w h.key (by rw [deref_val]; exact ha.share.S) ha.share.formed.1 hw'.upto_ofFn (by norm_num) as ⟨out, ho⟩
  step as ⟨u, back, hu, hback⟩
  step with mu_spec hp msg as ⟨mu, hmu⟩
  refine ⟨?_, h.key, h.nonces, ?_, h.issued⟩
  · rw [Gives, Sent, ho, hd, range_map_ofFn]
    congr 2; funext c; simp [send1]
  · simp only [hback, alloc.vec.Vec.set_val_eq, ej, hu]
    exact forall₂_set h.held _ ⟨by simpa only [ej] using ha.share, ha.mine, rfl, hmu, hd⟩

theorem round2_spec (hX : Plays X O) (hp : IsPublic p P) (h : IsSigner O x s) (b : Slice U8) (hb : Small b.val) :
    x.round2 p b ⦃ r x' => Gives Sent r (s.round2 O (bytes b.val)).1 ∧ IsSigner O x' (s.round2 O (bytes b.val)).2 ⦄ := by
  have bad : (∀ y, request2 y ≠ bytes b.val) → Gives Sent (.Err .Malformed) (s.round2 O (bytes b.val)).1 ∧
      IsSigner O x (s.round2 O (bytes b.val)).2 := fun t => by
    simp only [Signer.round2, read_none t]; exact ⟨rfl, h⟩
  have := sizes
  unfold sign.Signer.round2
  rw [h.key.serves hp, bind_tc_ok, if_pos rfl]
  step as ⟨r, hr⟩
  step with read_name_spec r hr as ⟨r1, r2, h1⟩
  rcases r1 with ⟨l, g, t⟩ | e
  swap
  · obtain ⟨rfl, no⟩ := h1
    simp only [branch_err, residual, bind_tc_ok, spec_ok]
    exact bad fun y t => no y.1 _ trivial t.symm
  obtain ⟨n, b1, hn, -, e1, a1⟩ := h1
  simp only [branch_ok, bind_tc_ok]
  step with values_spec r2 key.E_VALUES a1 (by omega) as ⟨r3, r4, h3⟩
  rcases r3 with v | e
  swap
  · obtain ⟨rfl, no⟩ := h3
    simp only [branch_err, residual, bind_tc_ok, spec_ok]
    exact bad fun y t => no (ofFn y.2) [] (by simp [sizes]) (by simpa using (Name.bytes_append_inj (t.trans e1)).2.symm)
  obtain ⟨k, b2, hv, hk, rfl, a2⟩ := h3
  obtain ⟨e, rfl⟩ := exists_ofFn (hk.trans sizes.2.2.1)
  simp only [branch_ok, bind_tc_ok]
  step with end_spec r4 a2 as ⟨r7, h7⟩
  subst h7
  by_cases fin : b2 = []
  swap
  · simp only [if_neg fin, branch_err, residual, bind_tc_ok, spec_ok]
    refine bad fun y t => fin ?_
    exact (wire_append_inj (a := []) (small_vals y.2) (small_vals e) (by simpa using (Name.bytes_append_inj (t.trans e1)).2)).2.symm
  subst fin
  have got : read request2 (bytes b.val) = some (n, e) := by
    rw [e1, List.append_nil]; exact read_enc (x := (n, e)) fun _ => request2_inj
  simp only [Signer.round2, got, if_true, branch_ok, bind_tc_ok]
  step with digits_of_spec v.deref (by rw [deref_val]; exact hv) as ⟨dg, hdg⟩
  step with at_stage_signer h hn .First as ⟨r8, h8⟩
  rcases r8 with j | e
  swap
  · obtain ⟨rfl, no⟩ := h8
    simp only [branch_err, residual, bind_tc_ok, spec_ok]
    split
    · rename_i t; exact absurd rfl (no _ t)
    · exact ⟨rfl, h⟩
  obtain ⟨ej, hj, ⟨a, st⟩, e8, rfl, tag, ha⟩ := h8
  obtain ⟨msg, rfl⟩ : ∃ m, st = .first m := by cases st <;> simp_all [Stage.tag]
  obtain ⟨-, hmu, hch⟩ := ha.stage
  simp only [e8, branch_ok, bind_tc_ok]
  set u := x.attempts.val[j.val] with hu
  have get : x.attempts.index_usize j = ok u := by
    obtain ⟨y, e, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec x.attempts j hj)
    exact e
  simp only [get, bind_tc_ok, clone_words]
  step with w1_of_spec u.share.d_low.deref dg.deref (by rw [deref_val]; exact ha.share.d) (by rw [deref_val]; exact hdg) as ⟨w1, hw1⟩
  step with challenge_spec u.mu w1.deref (by rw [deref_val]; exact hw1) as ⟨ct, ch, hct, hc⟩
  step with next_link_spec hX u.chain v.deref (by rw [deref_val]; exact hv) (by simp) as ⟨d, hd⟩
  step as ⟨me, hme⟩
  have hN := P.signers.2.2
  have em : me.val = s.key.me.val := by rw [hme, ← h.key.me]; have := h.key.me; have := s.key.me.2; scalar_tac
  step as ⟨at', hat⟩
  rw [deref_val, idxOf_signers ha.share.S me s.key.me em] at hat
  have lt : at'.val < a.S.length := hat ▸ List.idxOf_lt_length_of_mem ha.mine
  step with weight_of_spec hN u.share.signers.deref at' (by rw [deref_val]; exact ha.share.S) ha.share.formed.1 lt as ⟨lam, hl⟩
  simp only [hat, List.getElem_idxOf] at hl
  step with responses_spec x.key u.share lam ch hp h.key ha.share hl hc as ⟨w, hw⟩
  step with padded_spec hX x u.share.signers.deref d w h.key (by rw [deref_val]; exact ha.share.S) ha.share.formed.1 hw.upto
    (by simp) as ⟨out, ho⟩
  step as ⟨u', back, hu', hback⟩
  rw [hmu] at hct hc
  refine ⟨?_, h.key, h.nonces, ?_, h.issued⟩
  · rw [Gives, Sent, ho, hd, hch, hmu]
    exact congrArg wire (add_two _ _ _)
  · simp only [hback, alloc.vec.Vec.set_val_eq, ej, hu']
    exact forall₂_set h.held _ ⟨by simpa only [← ej] using ha.share, ha.mine, rfl, by simpa only [← ej] using hmu, hch ▸ hd, hv, hw1, hct, hc⟩

theorem round3_spec (hX : Plays X O) (hp : IsPublic p P) (h : IsSigner O x s) (b : Slice U8) (hb : Small b.val) :
    x.round3 p b ⦃ r x' => Gives Sent r (s.round3 O (bytes b.val)).1 ∧ IsSigner O x' (s.round3 O (bytes b.val)).2 ⦄ := by
  have bad : (∀ y, request3 y ≠ bytes b.val) → Gives Sent (.Err .Malformed) (s.round3 O (bytes b.val)).1 ∧
      IsSigner O x (s.round3 O (bytes b.val)).2 := fun t => by
    simp only [Signer.round3, read_none t]; exact ⟨rfl, h⟩
  have := sizes
  have wide := Wide.max
  unfold sign.Signer.round3
  rw [h.key.serves hp, bind_tc_ok, if_pos rfl]
  step as ⟨r, hr⟩
  step with read_name_spec r hr as ⟨r1, r2, h1⟩
  rcases r1 with ⟨l, g, t⟩ | e
  swap
  · obtain ⟨rfl, no⟩ := h1
    simp only [branch_err, residual, bind_tc_ok, spec_ok]
    exact bad fun y t => no y.1 _ trivial (by rw [← t, request3, List.append_assoc])
  obtain ⟨n, b1, hn, -, e1, a1⟩ := h1
  have shape : ∀ y, request3 y = bytes b.val → b1 = wire (ofFn y.2.1) ++ wire (ofFn y.2.2) := fun y t => by
    rw [e1, request3, List.append_assoc] at t; exact (Name.bytes_append_inj t).2.symm
  simp only [branch_ok, bind_tc_ok]
  step with values_spec r2 key.N1 a1 (by omega) as ⟨r3, r4, h3⟩
  rcases r3 with v | e
  swap
  · obtain ⟨rfl, no⟩ := h3
    simp only [branch_err, residual, bind_tc_ok, spec_ok]
    exact bad fun y t => no (ofFn y.2.1) _ (by simp [sizes]) (shape y t)
  obtain ⟨k, b2, hv, hk, rfl, a2⟩ := h3
  obtain ⟨psi, ek⟩ := exists_ofFn (n := 5 * 256) (hk.trans sizes.1)
  subst ek
  have shape2 : ∀ y, request3 y = bytes b.val → b2 = wire (ofFn y.2.2) := fun y t =>
    (wire_append_inj (x := ofFn psi) (y := ofFn y.2.1) (small_vals psi) (small_vals y.2.1) (shape y t)).2
  simp only [branch_ok, bind_tc_ok]
  step with values_spec r4 key.N2 a2 (by omega) as ⟨r5, r6, h5⟩
  rcases r5 with v' | e
  swap
  · obtain ⟨rfl, no⟩ := h5
    simp only [branch_err, residual, bind_tc_ok, spec_ok]
    exact bad fun y t => no (ofFn y.2.2) [] (by simp [sizes]) (by rw [shape2 y t, List.append_nil])
  obtain ⟨k, b3, hv', hk, rfl, a3⟩ := h5
  obtain ⟨psi', ek⟩ := exists_ofFn (n := 6 * 256) (hk.trans sizes.2.1)
  subst ek
  simp only [branch_ok, bind_tc_ok]
  step with end_spec r6 a3 as ⟨r7, h7⟩
  subst h7
  by_cases fin : b3 = []
  swap
  · simp only [if_neg fin, branch_err, residual, bind_tc_ok, spec_ok]
    refine bad fun y t => fin ?_
    exact (wire_append_inj (b := []) (small_vals psi') (small_vals y.2.2) (by rw [shape2 y t, List.append_nil])).2
  subst fin
  have got : read request3 (bytes b.val) = some (n, psi, psi') := by
    rw [e1, List.append_nil, ← List.append_assoc]; exact read_enc (x := (n, psi, psi')) fun _ => request3_inj
  simp only [Signer.round3, got, if_true, branch_ok, bind_tc_ok]
  step with at_stage_signer h hn .Second as ⟨r8, h8⟩
  rcases r8 with j | e
  swap
  · obtain ⟨rfl, no⟩ := h8
    simp only [branch_err, residual, bind_tc_ok, spec_ok]
    split
    · rename_i t; exact absurd rfl (no _ t)
    · exact ⟨rfl, h⟩
  obtain ⟨ej, hj, ⟨a, st⟩, e8, rfl, tag, ha⟩ := h8
  obtain ⟨msg, e, rfl⟩ : ∃ m e, st = .second m e := by cases st <;> simp_all [Stage.tag]
  obtain ⟨-, hmu, hch, fx⟩ := ha.stage
  simp only [e8, branch_ok, bind_tc_ok]
  step with take_attempt_spec x j hj as ⟨o, y, ho, hy1, hy2, hy4, hy3⟩
  subst ho
  set u := x.attempts.val[j.val] with hu
  have hy : IsSigner O y { s with held := s.held.eraseIdx (s.place a.id) } :=
    ⟨hy1 ▸ h.key, hy2 ▸ h.nonces, by rw [hy3, ej]; exact forall₂_eraseIdx h.held _, hy4 ▸ h.issued⟩
  have hk : IsHolderKey y.key s.key := hy.key
  simp only [core.option.Option.ok_or, branch_ok, bind_tc_ok]
  have hc : IsHat u.c_hat (Wrapped.chal H (P.mu msg) (Layer.highOfPacked a.d e)) := fx.challenge
  step with ct0_spec u.c_hat hp hc as ⟨c0, hc0⟩
  step with (tests u.share.d_low.deref u.w1.deref v.deref v'.deref c0.deref).1 a.d (Layer.highOfPacked a.d e, psi, psi') P.t _
    (by rw [deref_val]; exact ha.share.d) ha.share.formed.2.2 (by rw [deref_val]; exact fx.high) (by rw [deref_val]; exact hv)
    (by rw [deref_val]; exact hv') (by rw [deref_val]; exact hc0) as ⟨pass, hpass⟩
  subst hpass
  simp only [decide_eq_true_eq]
  rw [← Wrapped.chal]
  split_ifs with c
  swap
  · exact (spec_ok _).2 ⟨rfl, hy⟩
  simp only [clone_words, bind_tc_ok]
  have l1 := hv.length
  have l2 := hv'.length
  simp only [List.length_ofFn] at l1 l2
  step with extend_spec' core.clone.CloneU32 (fun _ => rfl) v v'.deref (by rw [deref_val]; omega) as ⟨cl, hcl⟩
  step with next_link_spec hX u.chain cl.deref (by rw [deref_val, hcl, deref_val]; exact hv.append hv') (by simp) as ⟨d, hd⟩
  step as ⟨me, hme⟩
  have hN := P.signers
  have em : me.val = s.key.me.val := by rw [hme, ← hk.me]; have := hk.me; have := s.key.me.2; scalar_tac
  step as ⟨at', hat⟩
  rw [deref_val, idxOf_signers ha.share.S me s.key.me em] at hat
  have lt : at'.val < a.S.length := hat ▸ List.idxOf_lt_length_of_mem ha.mine
  step as ⟨i, hi⟩
  have ei : i.val = s.key.me.val := by rw [hi, ← em]; scalar_tac
  obtain ⟨kl, kg⟩ := hk.holder.get
  have := s.key.me.2
  step as ⟨own, hown⟩
  have ek : bytes own.val = s.key.holder s.key.me := by rw [← kg s.key.me (by omega), hown]; simp only [ei]
  step with draw_spec hX own d me as ⟨sd, hsd⟩
  have lS : u.share.signers.len.val = P.T := by rw [vec_len_val, (signers_get ha.share.S).1]; exact ha.share.formed.2.1
  step as ⟨j1, hj1⟩
  step as ⟨j2, hj2⟩
  step with at_m as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step with at_m as ⟨i3, hi3⟩
  have lv := ha.share.share.length
  rw [Share.flat_length] at lv
  step as ⟨m0, hm0, lm0⟩
  step with extend_spec' core.clone.CloneU32 (fun _ => rfl) (alloc.vec.Vec.with_capacity U32 j2) m0
    (by rw [with_capacity_val, List.length_nil, zero_add]; exact m0.property) as ⟨m1, hm1⟩
  rw [with_capacity_val, List.nil_append] at hm1
  have hm : Holds m1.val (ofFn a.share.2.2.2.1) := by
    have := ha.share.share.slice 3124 640
    rw [flat_m] at this
    rw [hm1, hm0, hi3, hi2, hi1]; simpa [List.slice, sizes] using this
  step with unlocking_spec hX d me sd hsd as ⟨hide, hh⟩
  step with round3_loop0_spec key.M_VALUES m1 hide (by rw [sizes.2.2.2]; exact hm.upto_ofFn)
    (by rw [sizes.2.2.2]; exact hh.upto_ofFn) as ⟨m2, hm2⟩
  rw [wipe_words, bind_tc_ok]
  step with public_part_spec u.c_hat hp hc as ⟨pp, hpp⟩
  step with vector_spec u.e.deref v.deref v'.deref (by rw [deref_val]; exact fx.claim) (by rw [deref_val]; exact hv)
    (by rw [deref_val]; exact hv') as ⟨vv, hvv⟩
  step with round3_loop1_spec pp.len pp vv (by rw [vec_len_val, hpp.length_eq, List.length_ofFn]) hpp hvv as ⟨df, hdf⟩
  step with inner_spec y.key.k.deref df.deref (by rw [deref_val]; exact hk.K) (by rw [deref_val]; exact hdf) as ⟨ip, hip⟩
  step with plus_spec hsd hip as ⟨op, hop⟩
  have wipe : zeroize.Zeroize.Blanket.zeroize (extension.Ext.Insts.ZeroizeDefaultIsZeroes 11#usize) sd ⦃ _ => True ⦄ := by
    simp [zeroize.Zeroize.Blanket.zeroize, extension.Ext.Insts.CoreDefaultDefault.default]
  step with wipe
  step with weight_of_spec hN.2.2 u.share.signers.deref at' (by rw [deref_val]; exact ha.share.S) ha.share.formed.1 lt as ⟨lam, hl⟩
  simp only [hat, List.getElem_idxOf] at hl
  rw [sizes.2.2.2, upto_iff, range_map_ofFn] at hm2
  step with round3_loop2_spec y u.share u.c_hat u.share.signers.len at' m2 op lam hk ha.share hc
    (by rw [vec_len_val, (signers_get ha.share.S).1]) hat hm2 (by simp) hop hl as ⟨w, hw⟩
  have hT : a.S.length = P.T := ha.share.formed.2.1
  step with padded_spec hX y u.share.signers.deref d w hk (by rw [deref_val]; exact ha.share.S) ha.share.formed.1 hw.upto
    (by rw [List.length_append, flatF_length, List.length_ofFn]; omega) as ⟨out, ho⟩
  refine ⟨?_, hy⟩
  rw [Gives, Sent, ho, add_third ha.share.formed.1, hd, hch, ek, em]
  refine congrArg wire (flat_third_congr (funext fun c => ?_) fun i hi => ?_)
  · simp [send3, HolderKey.seed]
  · simp only [send3, Layer.lockOf, HolderKey.seed, Prod.snd_add, Pi.add_apply, List.mem_toFinset, hi, if_true, smul_sum, smul_comm (_ : ℤ)]

omit [Wide] X in
theorem pins : Pins := by
  refine ⟨?_, fun _ _ _ _ _ _ => one_setting⟩
  intro X p
  have no {k : key.HolderKey} (h : ¬ Pinned k.kid k.pin p) : k.serves p = ok false := by rw [holder_serves, decide_eq_false h]
  have acc : ∀ k nonces b, ¬ Pinned k.kid k.pin p → hand_off.accept p k nonces b = ok (.Err .Rule, nonces) := fun k n b h => by
    unfold hand_off.accept; rw [no h, bind_tc_ok, if_neg Bool.false_ne_true]
  refine ⟨(holder_serves · p), (helper_serves · p), fun x msg b h => ⟨?_, ?_, ?_, ?_⟩, acc,
    fun k kid rid shape groups h => new_other p k kid rid shape groups h, fun x b h => ?_⟩
  · unfold sign.Signer.take; rw [acc _ _ _ h, bind_tc_ok]; show (do let cf ← core.result.Result.Insts.CoreOpsTry.branch (.Err Abort.Rule); _) = _
    simp only [bind_tc_ok, branch_err, residual]
  · unfold sign.Signer.round1; rw [no h, bind_tc_ok, if_neg Bool.false_ne_true]
  · unfold sign.Signer.round2; rw [no h, bind_tc_ok, if_neg Bool.false_ne_true]
  · unfold sign.Signer.round3; rw [no h, bind_tc_ok, if_neg Bool.false_ne_true]
  · unfold hand_off.Sender.hand_off
    rw [array_ne, bind_tc_ok]
    split
    · rfl
    · rw [helper_serves, decide_eq_false (h.resolve_left (by simpa using ‹¬ decide (p.kid ≠ x.kid) = true›)), bind_tc_ok,
        if_neg Bool.false_ne_true]

omit X in
theorem names_spec (x : sign.Signer) :
    x.names ⦃ l => l.val = x.attempts.val.map fun a => (a.share.label, a.share.group, a.share.lane) ⦄ := by
  unfold sign.Signer.names sign.Signer.names_loop
  refine index_loop _ (fun k o => o.val = (x.attempts.val.take k).map fun a => (a.share.label, a.share.group, a.share.lane))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e h
    have hi : i.val < x.attempts.val.length := by simpa using hi
    have lo : o.val.length ≤ i.val := by rw [h]; simp
    simp only [sign.Signer.names_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step as ⟨a, ha⟩
    step as ⟨o', ho⟩
    exact ⟨_, rfl, by rw [ho, h, ha, Hand.take_succ_at hi, List.map_append]; rfl⟩
  · intro it it' o e h
    simp only [sign.Signer.names_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩

omit X in
theorem drops : Drops := by
  intro O P x s h
  refine ⟨fun l g t n h1 h2 h3 => ?_, fun v => ?_, ?_⟩
  · unfold sign.Signer.close
    step with find_spec as ⟨i, hi⟩
    rw [place_eq h ⟨h1, h2, h3⟩] at hi
    have len := h.held.length_eq
    have le : s.place n ≤ s.held.length := List.findIdx_le_length
    have iff : s.place n < s.held.length ↔ ∃ a ∈ s.held, a.1.id = n := by rw [Signer.place, List.findIdx_lt_length]; simp
    split_ifs with c
    · have : ¬ s.place n < s.held.length := by rw [← hi, c, vec_len_val]; omega
      rw [spec_ok, List.eraseIdx_of_length_le (by omega)]
      exact ⟨by simp [← iff, this], h⟩
    · have lt : i.val < x.attempts.val.length := lt_of_le_of_ne (by omega) fun e => c (UScalar.eq_of_val_eq (by rw [e, vec_len_val]))
      step with take_attempt_spec x i lt as ⟨o, y, _, k1, k2, k4, k3⟩
      exact ⟨iff_of_true trivial (iff.1 (by omega)), k1 ▸ h.key, k2 ▸ h.nonces, by rw [k3, hi]; exact forall₂_eraseIdx h.held _, k4 ▸ h.issued⟩
  · unfold sign.Signer.forget_nonce
    step with Hand.live_place_spec as ⟨i, hi⟩
    rw [deref_val] at hi
    step with (show sign.Signer.forget_nonce_loop ⟨0#usize, x.nonces.len⟩ x.nonces i (alloc.vec.Vec.with_capacity _ x.nonces.len) ⦃ k =>
      k.val = x.nonces.val.eraseIdx i.val ⦄ from Hand.strike_spec x.nonces i) as ⟨k, hk⟩
    have inj : Function.Injective fun a : Array U8 64#usize => bytes a.val := fun a b e => Aeneas.Std.Array.ext _ _ (bytes_injective e)
    refine ⟨?_, h.key, ?_, h.held, h.issued⟩
    · rw [← h.nonces, List.mem_map_of_injective inj, decide_eq_true_iff, UScalar.lt_equiv, vec_len_val, hi, List.idxOf_lt_length_iff]
    · rw [Strings, hk, hi, ← h.nonces, ← List.erase_eq_eraseIdx_of_idxOf rfl, List.map_erase inj]
  · refine spec_mono (names_spec x) fun l e => ?_
    rw [e, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact h.held.imp fun _ _ r => r.share.id

omit X in
theorem signs : Signs := by
  intro X O P p hX hp
  have wide := Wide.max
  refine ⟨fun key y hk => ⟨(spec_ok _).2 ⟨hk, rfl, .nil, rfl⟩, fun n => by
      simp only [sign.Signer.resume, sign.Signer.new, bind_tc_ok, spec_ok]; exact ⟨hk, rfl, .nil, rfl⟩⟩,
    fun x s h => ⟨(spec_ok _).2 h.key.me, ⟨(spec_ok _).2 ?_, (spec_ok _).2 h.issued⟩, fun seed sm => ?_,
    fun b hb => ⟨fun sm => ?_, fun msg => round1_spec hX hp h msg b hb, round2_spec hX hp h b hb, round3_spec hX hp h b hb⟩⟩⟩
  · rw [vec_len_val, h.held.length_eq]
  · unfold sign.Signer.nonce Signer.issue
    have cnt := h.issued
    have last : x.issued = core.num.U64.MAX ↔ ¬ s.issued + 1 < 2 ^ 64 := by
      have top : (core.num.U64.MAX : U64).val = 2 ^ 64 - 1 := rfl
      have := x.issued.hBounds
      exact ⟨fun e => by rw [← cnt, e, top]; omega, fun e => UScalar.eq_of_val_eq (by rw [top]; scalar_tac)⟩
    by_cases few : s.issued + 1 < 2 ^ 64
    swap
    · rw [if_pos (last.2 few), if_neg few, spec_ok]; exact ⟨rfl, h⟩
    rw [if_neg fun e => last.1 e few, if_pos few]
    simp only [Std.lift, bind_tc_ok]
    obtain ⟨kl, kg⟩ := h.key.holder.get
    have := h.key.me
    have := s.key.me.2
    step as ⟨i, hi⟩
    step as ⟨a, ha⟩
    have ek : bytes a.val = s.key.holder s.key.me := by rw [← kg s.key.me (by omega), ha]; simp only [h.key.me]
    have call : ∀ l q, bytes l.val = label "signer-nonce" → parts q.val = [bytes a.val, le 4 s.key.me, bytes seed.val, le 8 s.issued] →
        hash.digest l q ⦃ r => bytes r.val = ofFn (O.digest (label "signer-nonce") [bytes a.val, le 4 s.key.me, bytes seed.val, le 8 s.issued]) ⦄ := fun l q e1 e2 => by
      rw [← e1, ← e2]
      refine hX.digest l q ⟨⟨fun t => by rw [t] at e1; exact absurd e1 (by decide), by rw [Small, ← bytes_length, e1]; decide⟩, fun t ht => ?_⟩
      have : bytes t.val ∈ parts q.val := List.mem_map_of_mem ht
      rw [e2, List.mem_cons, List.mem_cons, List.mem_cons, List.mem_singleton] at this
      rcases this with this | this | this | this <;> rw [Small, ← bytes_length, this] <;> simp
    step with call as ⟨n, hn⟩
    · decide
    · have hN := P.signers.2.2
      have me : (UScalar.cast .U32 x.key.me).val = s.key.me.val := by scalar_tac
      simp only [parts, Array.make, to_slice_val, List.map_cons, List.map_nil]
      simp [u32_bytes, u64_to_le, cnt, me]
    rw [ek] at hn
    simp only [ct.open, bind_tc_ok]
    have : x.nonces.val.length = s.nonces.length := by rw [← h.nonces, List.length_map]
    unfold Small at sm
    step as ⟨v, hv⟩
    exact ⟨hn, h.key, by rw [Strings, hv, List.map_append, h.nonces, List.map_singleton, hn]; rfl, h.held, by rw [hi, cnt]; rfl⟩
  · unfold sign.Signer.take Signer.take
    step with accepts' O P p x.key s.key x.nonces s.nonces b hX hp h.key h.nonces hb as ⟨r, v, h1, h2⟩
    have facts := accept_facts O s.key s.nonces (bytes b.val)
    rcases e : accept O s.key s.nonces (bytes b.val) with ⟨err | l, live⟩ <;> rw [e] at h1 h2 facts <;> rcases r with sh | err' <;>
      simp only [Gives] at h1
    · simp only [branch_err, residual, bind_tc_ok, spec_ok]
      exact ⟨h1, h.key, h2, h.held, h.issued⟩
    · obtain ⟨few, mine⟩ := facts l rfl
      have := h1.length_eq
      have := h.held.length_eq
      unfold Small at sm
      simp only [branch_ok, bind_tc_ok]
      step with take_loop_spec x.attempts sh sh.len (vec_len_val _) (by omega) as ⟨w, n, hw, hn, hs⟩
      refine ⟨by rw [Gives, vec_len_val, h1.length_eq], h.key, h2, hw ▸ List.rel_append h.held ?_, h.issued⟩
      have h3 := List.forall₂_reverse_iff.2 h1
      rw [← hn, List.forall₂_map_left_iff] at h3
      rw [List.forall₂_map_right_iff]
      exact (List.forall₂_and_left _ _).2 ⟨hs, h3⟩ |>.flip |> (List.forall₂_and_left _ _).2 ∘ (⟨fun a ha => mine a (List.mem_reverse.1 ha), ·⟩) |>.flip
        |>.imp fun a b t => ⟨t.2.2, t.1, t.2.1⟩

/-- Below the last count the call gives its nonce. -/
theorem nonce_runs (hX : Plays X O) (hp : IsPublic p P) (h : IsSigner O x s) (seed) (sm : Small s.nonces) (few : s.issued + 1 < 2 ^ 64) :
    ∃ v x', x.nonce seed = ok (.Ok v, x') ∧ bytes v.val = (s.nonce O (bytes seed.val)).1 ∧ IsSigner O x' (s.nonce O (bytes seed.val)).2 := by
  obtain ⟨⟨r, x'⟩, run, h1, h2⟩ := spec_imp_exists (((signs O P p hX hp).2 x s h).2.2.1 seed sm)
  rw [Signer.issue, if_pos few] at h1 h2
  rcases r with v | e
  · exact ⟨v, x', run, h1, h2⟩
  · exact h1.elim
end Refine.GyreHelped
