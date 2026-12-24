import Rust.Proof.Code.KemKey
import Rust.Proof.Code.KemNoise
import Rust.Proof.Code.KemSmall

/-! Functions of frodo::kem meet their Verus contracts. -/

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem

variable [Unspecified] [Outside] [Contracts]

attribute [-step] core.slice.Slice.split_at.spec core.slice.Slice.split_at_mut.spec
  core.slice.Slice.copy_from_slice.step_spec alloc.vec.from_elem_spec Aeneas.Std.Array.to_slice_mut_spec
  as_slice_spec as_mut_slice_spec Contracts.sample frodo.buf.Heap.bytes_mut_spec frodo.buf.Lanes.zeroed_spec
attribute [local step] kem_split8 kem_split8_mut copy8 zeros8 to_slice8 to_slice8_mut as_slice8 as_mut_slice8 sample8 clone8
  heap_mut8 zero25

section

theorem cut8 (s : Aeneas.Std.Slice U8) (n : Usize) (h : n.val ≤ Seq.len (by8 s.val)) :
    core.slice.Slice.split_at s n ⦃ s0 s1 =>
      Seq.len (by8 s0.val) = n.val ∧ Seq.len (by8 s1.val) + n.val = Seq.len (by8 s.val) ∧
      by8 s0.val = Seq.take (by8 s.val) n.val ∧ by8 s1.val = Seq.skip (by8 s.val) n.val ⦄ := by
  apply WP.spec_mono (kem_split8 s n h)
  rintro ⟨a, b⟩ ⟨h1, h2, h3⟩
  exact ⟨h1, by omega, h3⟩

theorem carve8 (s : Aeneas.Std.Slice U8) (n : Usize) (h : n.val ≤ Seq.len (by8 s.val)) :
    core.slice.Slice.split_at_mut s n ⦃ res back =>
      Seq.len (by8 res.1.val) = n.val ∧ Seq.len (by8 res.2.val) + n.val = Seq.len (by8 s.val) ⦄ := by
  apply WP.spec_mono (kem_split8_mut s n h)
  rintro ⟨⟨a, b⟩, back⟩ ⟨h1, h2, _⟩
  exact ⟨h1, by dsimp only at *; omega⟩

attribute [local irreducible] params keygen encaps decaps shake noise_matrices derive generate mat smat pack unpack bits decrypt mat_add mat_mul encode product_spec_scratch_len ready all_small rate noise_len packed_len c2_len ct_len pk_len sk_len Kem.work_len_spec mod by8 by64 Seq.len Seq.take Seq.skip Seq.add vParamSet

set_option hygiene false in
local macro "kl2" : tactic => `(tactic| first
  | with_reducible assumption | with_reducible exact hc1.1 | with_reducible exact hc1.2 | omega
  | (simp only [UScalar.ofNatCore_val_eq]; first | done | omega) | exact hc1.1 | fail "side condition")

local syntax "sq " ("with " term:max)? "⟨" Lean.binderIdent,* "⟩" : tactic
local macro_rules
  | `(tactic| sq ⟨$xs,*⟩) => `(tactic| step -grind -threadGrindState as ⟨$xs,*⟩ by kl2)
  | `(tactic| sq with $t ⟨$xs,*⟩) => `(tactic| step -grind -threadGrindState with $t as ⟨$xs,*⟩ by kl2)

@[step] theorem frodo.kem.encrypt_packed_spec (engine : fastfrodo.frodo.hash.Engine) (pk : fastfrodo.frodo.kem.PublicKey) (u : Aeneas.Std.Slice Std.U8) (seed_se : Aeneas.Std.Slice Std.U8) (c1 : Aeneas.Std.Slice Std.U8) (c2 : Aeneas.Std.Slice Std.U8) (a : Aeneas.Std.Array Std.U64 25#usize)
    (hc1 : Engine.chosen engine)
    (h1 : PublicKey.wf pk)
    (h2 : Seq.len (by8 u.val) = (params (vParamSet pk.set)).len_sec / 8)
    (h3 : Seq.len (by8 seed_se.val) = (params (vParamSet pk.set)).len_se / 8)
    (h4 : Seq.len (by8 c1.val) = packed_len (params (vParamSet pk.set)))
    (h5 : Seq.len (by8 c2.val) = c2_len (params (vParamSet pk.set)))
    (h6 : (by64 a.val) = zero_lanes) :
    fastfrodo.frodo.kem.encrypt_packed engine pk u seed_se c1 c2 a ⦃ r c1' c2' a' =>
      Seq.len (by8 c1'.val) = Seq.len (by8 c1.val) ∧
      Seq.len (by8 c2'.val) = Seq.len (by8 c2.val) ∧
      (by8 c1'.val) = pack (params (vParamSet pk.set)) (encrypt (params (vParamSet pk.set)) (by8 pk.pk.val) (by8 u.val) (by8 seed_se.val)).1 8 (params (vParamSet pk.set)).n ∧
      (by8 c2'.val) = pack (params (vParamSet pk.set)) (encrypt (params (vParamSet pk.set)) (by8 pk.pk.val) (by8 u.val) (by8 seed_se.val)).2 8 8 ∧
      r.val ≤ Seq.len (by8 c1'.val) ∧
      mod (r.val : Int) (rate (vParamSet pk.set) : Int) = 0 ∧
      (by64 a'.val) = absorb_blocks zero_lanes (Seq.take (by8 c1'.val) (r.val : Int)) (rate (vParamSet pk.set)) ⦄ := by
  unfold fastfrodo.frodo.kem.encrypt_packed
  obtain ⟨nh, la, -, -, -, -, z2, z3, -, z4, -, -, -, -, z5, -, -, -, -, -, -, z7, z8, -, z9⟩ := (sizes (vParamSet pk.set)).2.2
  have hsm := small_val
  have hsl := slack_val
  generalize fastfrodo.frodo.params.SMALL_LEN = sm at *
  try generalize fastfrodo.frodo.buf.ALIGN_SLACK = sl at *
  have w8 : Generator.wf pk.generator (vParamSet pk.set) := h1.2.2.2.2.2.2.2
  have w7 : by8 pk.generator.seed.val = Seq.take (by8 pk.pk.val) 16 := h1.2.2.2.2.2.2.1
  sq ⟨scratch_len, u1, u2⟩
  sq ⟨i, hi⟩
  sq ⟨i1, hi1⟩
  sq ⟨i2, hi2⟩
  sq ⟨i3, hi3⟩
  sq ⟨space, hsp⟩
  sq ⟨s, bk0, a1, _⟩
  sq ⟨s1, bk1, a2⟩
  sq with carve8 ⟨scratch, rest, bk2, a3, a4⟩
  sq ⟨s2, bk3, a5⟩
  sq ⟨i4, hi4⟩
  sq with carve8 ⟨product, rest1, bk4, a6, a7⟩
  sq with carve8 ⟨vt, rest2, bk5, a8, a9⟩
  sq with carve8 ⟨c, stream, bk6, a10, a11⟩
  sq ⟨r, x1, c11, x2, scratch1, a', f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩
  obtain ⟨s11, e2, absorbed⟩ := r
  dsimp only at f2 f3 f4 f5 f6 f8 f9 f10 f11 ⊢
  sq ⟨x3, c3, g1, g2⟩
  have g3 : 8 * Seq.len (by8 c2.val) = (params (vParamSet pk.set)).log_q * (8 * 8) := by rw [h5]; exact (lemma_sizes _).2.2.2.1
  sq with (frodo.codec.pack_spec (n1 := 8) (n2 := 8)) ⟨c21, k1, k2, _⟩
  refine ⟨f1, k1, ?_, ?_, f9, f10, f11⟩
  · rw [f7, w7]; simp only [encrypt, cut, la, nh]; rfl
  · rw [k2, g2, f6, f8]; simp only [encrypt, cut, la, nh]; rfl

@[step] theorem frodo.kem.encrypt_into_spec (engine : fastfrodo.frodo.hash.Engine) (pk : fastfrodo.frodo.kem.PublicKey) (u : Aeneas.Std.Slice Std.U8) (seed_se : Aeneas.Std.Slice Std.U8) (product : Aeneas.Std.Slice Std.U8) (work : Aeneas.Std.Slice Std.U8) (scratch : Aeneas.Std.Slice Std.U8) (a : Aeneas.Std.Array Std.U64 25#usize) (input : Aeneas.Std.Slice Std.U8)
    (hc1 : Engine.chosen engine)
    (h1 : PublicKey.wf pk)
    (h2 : Seq.len (by8 u.val) = (params (vParamSet pk.set)).len_sec / 8)
    (h3 : Seq.len (by8 seed_se.val) = (params (vParamSet pk.set)).len_se / 8)
    (h4 : Seq.len (by8 product.val) = 16 * (params (vParamSet pk.set)).n)
    (h5 : ((Seq.len (by8 product.val) + Seq.len (by8 work.val) : Nat) : Int) = Kem.work_len_spec (vParamSet pk.set))
    (h6 : Seq.len (by8 scratch.val) = product_spec_scratch_len engine.form (vParamSet pk.set))
    (h7 : mod (Seq.len (by8 input.val) : Int) (rate (vParamSet pk.set) : Int) = 0)
    (h8 : Seq.len (by8 input.val) ≤ ct_len (params (vParamSet pk.set))) :
    fastfrodo.frodo.kem.encrypt_into engine pk u seed_se product work scratch a input ⦃ r work' product' scratch' a' =>
      Seq.len (by8 product'.val) = Seq.len (by8 product.val) ∧
      Seq.len (by8 r.1.val) = 16 * (params (vParamSet pk.set)).n ∧
      Seq.len (by8 r.2.val) = 128 ∧
      (mat (params (vParamSet pk.set)) (by8 r.1.val) 8 (params (vParamSet pk.set)).n, mat (params (vParamSet pk.set)) (by8 r.2.val) 8 8) = encrypt (params (vParamSet pk.set)) (by8 pk.pk.val) (by8 u.val) (by8 seed_se.val) ∧
      (by64 a'.val) = absorb_blocks (by64 a.val) (by8 input.val) (rate (vParamSet pk.set)) ⦄ := by
  unfold fastfrodo.frodo.kem.encrypt_into
  obtain ⟨nh, la, -, -, -, -, z2, z3, -, z4, -, -, -, -, z5, -, -, -, -, -, -, z7, z8, -, z9⟩ := (sizes (vParamSet pk.set)).2.2
  have hsm := small_val
  have hsl := slack_val
  generalize fastfrodo.frodo.params.SMALL_LEN = sm at *
  try generalize fastfrodo.frodo.buf.ALIGN_SLACK = sl at *
  have w8 : Generator.wf pk.generator (vParamSet pk.set) := h1.2.2.2.2.2.2.2
  have w7 : by8 pk.generator.seed.val = Seq.take (by8 pk.pk.val) 16 := h1.2.2.2.2.2.2.1
  sq with carve8 ⟨vt, rest, bk5, a8, a9⟩
  sq with carve8 ⟨c, stream, bk6, a10, a11⟩
  sq ⟨r, stream1, product1, scratch1, a', f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩
  obtain ⟨s1, b1, e2⟩ := r
  dsimp only at f2 f3 f4 f5 f6 f8 f9 f10 ⊢
  sq ⟨vt1, c1, g1, g2⟩
  refine ⟨f1, f3, g1, ?_, f7⟩
  rw [f9, g2, f8, f10, w7]; simp only [encrypt, cut, la, nh]; rfl

@[step] theorem frodo.kem.decaps_spec (form : fastfrodo.kernels.frodo.Form) (sk : fastfrodo.frodo.kem.SecretKey) (ct : Aeneas.Std.Slice Std.U8) (ss : Aeneas.Std.Slice Std.U8)
    (hc1 : form = Outside.form)
    (h1 : SecretKey.wf sk)
    (h2 : Seq.len (by8 ct.val) = ct_len (params (PublicKey.spec_set (SecretKey.spec_public sk))))
    (h3 : Seq.len (by8 ss.val) = (params (PublicKey.spec_set (SecretKey.spec_public sk))).len_sec / 8) :
    fastfrodo.frodo.kem.decaps form sk ct ss ⦃ ss' =>
      Seq.len (by8 ss'.val) = Seq.len (by8 ss.val) ∧
      (by8 ss'.val) = decaps (params (PublicKey.spec_set (SecretKey.spec_public sk))) (by8 ct.val) (SecretKey.spec_bytes sk) ⦄ := by
  unfold fastfrodo.frodo.kem.decaps
  obtain ⟨nh, -, -, -, z1, -, z2, z3, -, z4, -, -, z5, z6, -, -, z7, -, -, -, -, -, z8, -, z9⟩ := (sizes (vParamSet sk.public.set)).2.2
  have z10 := (lemma_noise_len (vParamSet sk.public.set)).2.1.1
  have hsm := small_val
  have hsl := slack_val
  generalize fastfrodo.frodo.params.SMALL_LEN = sm at *
  try generalize fastfrodo.frodo.buf.ALIGN_SLACK = sl at *
  simp only [PublicKey.spec_set, SecretKey.spec_public, SecretKey.spec_bytes] at h2 h3 ⊢
  obtain ⟨w1, w2, w3, _⟩ := h1
  have := len_val8 ct
  sq ⟨⟩
  sq ⟨⟩
  sq ⟨engine, hf, he⟩
  sq ⟨wide, hw⟩
  sq ⟨sec, hsec⟩
  sq ⟨i, hi⟩
  sq with cut8 ⟨c1, rest, a1, a2, a3, a4⟩
  sq ⟨i1, hi1⟩
  sq with cut8 ⟨c2, salt, b1, b2, b3, b4⟩
  sq ⟨s, hs0⟩
  simp only [SecretKey.spec_bytes] at hs0
  have : Seq.len (by8 s.val) = sk_len (params (vParamSet sk.public.set)) := by rw [hs0]; exact w2.1
  sq ⟨s1, pk', st0, pkh, p1, p2, p3, p4, p5, p6⟩
  rw [hs0] at p1 p2
  simp only [is_loadable, ← p1] at w2 w3
  have sm := (lemma_support_words (vParamSet sk.public.set) _ p5).2 w2.2.1
  sq ⟨scratch_len, u1, u2⟩
  sq ⟨i2, hi2⟩
  sq ⟨i3, hi3⟩
  sq ⟨i4, hi4⟩
  sq ⟨i5, hi5⟩
  sq ⟨i6, hi6⟩
  sq ⟨i7, hi7⟩
  sq ⟨space, hsp⟩
  sq ⟨s2, bk0, c0, _⟩
  sq ⟨s3, bk1, c1'⟩
  sq with carve8 ⟨m, rest1, bk2, c2', c3⟩
  sq with carve8 ⟨c, rest2, bk3, c4, c5⟩
  sq with carve8 ⟨scratch, rest3, bk4, c6, c7⟩
  sq ⟨s4, bk5, c8⟩
  sq with carve8 ⟨shared, work, bk6, c9, c10⟩
  sq ⟨message, _⟩
  sq ⟨s5, bk7, _, d2, _⟩
  sq with carve8 ⟨u, x1, bk8, d3, _⟩
  sq ⟨shared1, c3', x2, scratch1, u1', e1, e2, e3, e4, e5, e6, e7⟩
  sq ⟨kept, k1⟩
  sq ⟨derived, _⟩
  sq ⟨seed_se, k, x3, f1, f2, f3⟩
  sq ⟨a, ha⟩
  sq ⟨front, x4, g1, g2, g3⟩
  have g4 : Seq.len (by8 front.val) ≤ Seq.len (by8 ct.val) := by rw [← g1, Seq.len_add]; omega
  have g5 : Seq.len (by8 scratch1.val) = product_spec_scratch_len engine.form (vParamSet sk.public.set) := by rw [hf]; omega
  sq ⟨r, x5, shared2, x6, a', l1, l2, l3, l4, l5⟩
  obtain ⟨b2', c_again⟩ := r
  dsimp only at l2 l3 l4 ⊢
  sq ⟨s6, m1, m2⟩
  have : Seq.len (by8 s6.val) = 0 ∨ Seq.len (by8 s6.val) = 16 * (params (vParamSet sk.public.set)).n ∧
      mat (params (vParamSet sk.public.set)) (by8 s6.val) 8 (params (vParamSet sk.public.set)).n = unpack (params (vParamSet sk.public.set)) (by8 c1.val) 8 (params (vParamSet sk.public.set)).n := by
    rcases k1 with k1 | k1
    · exact .inl (by omega)
    · rw [m1, k1]; exact .inr ⟨by omega, e5⟩
  sq ⟨b1', x7, n1, n2⟩
  sq ⟨diff, o1⟩
  sq ⟨s7, bk9, _, q2, _⟩
  sq with carve8 ⟨k_hat, x8, bk10, q3, _⟩
  sq ⟨k_hat1, r1⟩
  have r2 : Seq.len (by8 k_hat1.val) = (params (vParamSet sk.public.set)).len_sec / 8 := by rw [r1]; split <;> omega
  have := mod_ct_lt (vParamSet sk.public.set) _ _ h2 r2
  have fl := len_val8 front
  have g6 : mod (front.len.val : Int) (rate (vParamSet sk.public.set)) = 0 := by rw [fl]; exact g2
  have g7 : by64 a'.val = absorb_blocks zero_lanes (Seq.take (by8 ct.val) (front.len.val : Int)) (rate (vParamSet sk.public.set)) := by
    rw [l5, ha, fl, ← g1, take_add _ _ _ rfl]
  sq ⟨y, ss1, t1, t2⟩
  have k8 : 8 * Seq.len (by8 ss.val) = (params (vParamSet sk.public.set)).len_sec := by kl2
  have ld := lemma_decaps (params (vParamSet sk.public.set)) (by8 ct.val) (by8 s1.val) (by8 pk'.val) (by8 st0.val) (by8 pkh.val) h2 p3 p4
    (by rw [(kem_lemma_dimensions _).2.2]; exact p5)
  rw [w1.2.1, w3, ← w2.2.2] at f3
  rw [w3] at l4
  have q1 : (cut (by8 ct.val) (packed_len (params (vParamSet sk.public.set)))) = (by8 c1.val, by8 rest.val) := by rw [a3, a4, hi]; rfl
  have q2' : (cut (by8 rest.val) (c2_len (params (vParamSet sk.public.set)))) = (by8 c2.val, by8 salt.val) := by rw [b3, b4, hi1]; rfl
  simp only [q1, q2', nh, ← e7, ← f3, ← l4] at ld
  refine ⟨t1, ?_⟩
  rw [t2, k8, p2, ld, r1]
  congr 2
  rw [n2, e6] at o1
  by_cases hd : diff.val = 0
  · rw [if_pos hd, if_pos (o1.1 hd)]
  · rw [if_neg hd, if_neg fun h => hd (o1.2 h)]

end

@[step] theorem frodo.kem.encaps_spec (form : fastfrodo.kernels.frodo.Form) (pk : fastfrodo.frodo.kem.PublicKey) (u : Aeneas.Std.Slice Std.U8) (salt : Aeneas.Std.Slice Std.U8) (ct : Aeneas.Std.Slice Std.U8) (ss : Aeneas.Std.Slice Std.U8)
    (hc1 : form = Outside.form)
    (h1 : PublicKey.wf pk)
    (h2 : Seq.len (by8 u.val) = (params (PublicKey.spec_set pk)).len_sec / 8)
    (h3 : Seq.len (by8 salt.val) = (params (PublicKey.spec_set pk)).len_salt / 8)
    (h4 : Seq.len (by8 ct.val) = ct_len (params (PublicKey.spec_set pk)))
    (h5 : Seq.len (by8 ss.val) = (params (PublicKey.spec_set pk)).len_sec / 8) :
    fastfrodo.frodo.kem.encaps form pk u salt ct ss ⦃ ct' ss' =>
      Seq.len (by8 ct'.val) = Seq.len (by8 ct.val) ∧
      Seq.len (by8 ss'.val) = Seq.len (by8 ss.val) ∧
      ((by8 ct'.val), (by8 ss'.val)) = encaps (params (PublicKey.spec_set pk)) (PublicKey.spec_bytes pk) (by8 u.val) (by8 salt.val) ⦄ := by
  unfold fastfrodo.frodo.kem.encaps
  have hs := sizes (vParamSet pk.set)
  try simp only [seed_a_eq, small_eq, slack_eq]
  simp only [PublicKey.spec_set, PublicKey.spec_bytes] at h2 h3 h4 h5 ⊢
  st ⟨⟩
  st ⟨⟩
  st ⟨engine, _, he⟩
  st ⟨derived, _⟩
  st ⟨seed_se, k, x, a1, a2, a3⟩
  st ⟨i, hi⟩
  st ⟨c1, rest, bk1, b1, b2, _, _, b5⟩
  st ⟨i1, hi1⟩
  st ⟨c2, c_salt, bk2, d1, d2, _, _, d5⟩
  st ⟨a, ha⟩
  st ⟨done1, c11, c21, a', f1, f2, f3, f4, f5, f6, f7⟩
  st ⟨c_salt1, g1, g2⟩
  have j1 := d5 c21 c_salt1 (by omega) (by kl)
  have j2 := b5 c11 (bk2 (c21, c_salt1)) (by omega) (by rw [j1, Seq.len_add]; kl)
  have j3 : Seq.len (by8 (bk1 (c11, bk2 (c21, c_salt1))).val) = Seq.len (by8 ct.val) := by
    rw [j2, j1, Seq.len_add, Seq.len_add]; kl
  st ⟨⟩
  have := mod_ct_lt (vParamSet pk.set) _ _ (j3.trans h4) a2
  rw [← take_add_le _ (by8 (bk2 (c21, c_salt1)).val) _ (by omega) (by omega), ← j2] at f7
  st ⟨y, ss1, r1, r2⟩
  have k8 : 8 * Seq.len (by8 ss.val) = (params (vParamSet pk.set)).len_sec := by kl
  have nh : (params (vParamSet pk.set)).n_hat = 8 := hs.2.2.1
  have le := lemma_encaps (params (vParamSet pk.set)) (by8 pk.pk.val) (by8 u.val) (by8 salt.val)
  rw [h1.2.1] at a3
  simp only [← a3, nh, ← f3, ← f4] at le
  refine ⟨j3, r1, ?_⟩
  rw [le, r2, k8, j2, j1, g1, ← add_assoc8]

end FrodoAsm.Verus.Kem
