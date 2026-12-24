import NistP.Small.Aeneas.P384.Words
import NistP.Small.Aeneas.P384.Arith
/-! # The two folds -/
namespace NistP.Small.Aeneas.F384
open _root_.Aeneas _root_.Aeneas.Std WP fastp
set_option exponentiation.threshold 1000

@[step] theorem fold_loop_spec (t : Slice U64) (s : Std.Array U64 5#usize) (f : Std.Array U64 4#usize) (h : 9 ≤ t.length) :
    p384.fold_loop { start := 0#usize, «end» := 4#usize } t 0#u64 s f ⦃ r => r.1.length = t.length ∧ r.2.val ≤ 1 ∧ (∀ k, k = 0 ∨ 5 ≤ k → z r.1.val k = z t.val k) ∧
      upto r.1.val 5 + 2 ^ 320 * r.2.val + z s.val 0 = z t.val 0 + upto s.val 5 + 2 ^ 64 * upto f.val 4 ⦄ := by
  unfold p384.fold_loop
  apply loop.spec_decr_nat (fun s => 4 - s.1.start.val) fun q => q.1.end = 4#usize ∧ q.1.start.val ≤ 4 ∧ q.2.1.length = t.length ∧ q.2.2.val ≤ 1 ∧
    (∀ k, k = 0 ∨ 5 ≤ k → z q.2.1.val k = z t.val k) ∧
    upto q.2.1.val (q.1.start.val + 1) + 2 ^ (64 * (q.1.start.val + 1)) * q.2.2.val + z s.val 0 = z t.val 0 + upto s.val (q.1.start.val + 1) + 2 ^ 64 * upto f.val q.1.start.val
  · rintro ⟨r, a, c⟩ ⟨he, hs, hl, hc, hk, hn⟩
    simp only at he hs hl hc hk hn
    unfold p384.fold_loop.body
    step as ⟨o, r', h1, h2⟩
    split at h1
    · obtain ⟨rfl, h1⟩ := h1
      have h4 : r.start.val < 4 := by scalar_tac
      simp only
      step as ⟨k, hk'⟩; step as ⟨u, hu⟩; step as ⟨v, hv⟩; step as ⟨w, c', hc', e⟩; step as ⟨a', ha'⟩
      have g (j) : z a'.val j = if j = k.val then w.val else z a.val j := by rw [ha', Slice.set_val_eq, z_set _ _ _ _ (by scalar_tac)]
      refine ⟨h2.trans he, by omega, by simp [ha', hl], hc', fun j hj => by rw [g, if_neg (by omega), hk j hj], ?_, by omega⟩
      rw [hu, hv, hk'] at e
      rw [h1]
      generalize r.start.val = i at *
      interval_cases i <;> simp only [upto, g, hk'] at hn ⊢ <;> simp at hn e ⊢ <;> omega
    · obtain ⟨rfl, h1⟩ := h1
      have : r.start.val = 4 := by scalar_tac
      simp only [spec_ok]
      rw [this] at hn; exact ⟨hl, hc, hk, by simpa only [Nat.reduceAdd, Nat.reduceMul] using hn⟩
  · exact ⟨rfl, by simp, rfl, by simp, fun _ _ => rfl, by simp [upto]⟩

theorem join (a b u v : U64) (hu : u.val = a.val <<< 32 % U64.size) (hv : v.val = b.val >>> 32) : (u ||| v).val = a.val % 2 ^ 32 * 2 ^ 32 + b.val / 2 ^ 32 := by
  have := z_lt [b] 0
  rw [UScalar.val_or, hu, hv, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, show U64.size = 2 ^ 32 * 2 ^ 32 by simp [U64.size, U64.numBits], Nat.mul_mod_mul_right, mul_comm,
    Nat.two_pow_add_eq_or_of_lt (by simp at this; omega)]

@[step] theorem fold_spec (t : Slice U64) (h3 bias : U64) (h : 9 ≤ t.length) (a : h3.val ≤ 1) (b : bias.val ≤ 1) :
    p384.fold t h3 bias ⦃ r => r.2.length = t.length ∧ r.1.val ≤ 1 ∧ (∀ k, 6 ≤ k → z r.2.val k = z t.val k) ∧ upto r.2.val 6 + 2 ^ 384 * r.1.val =
      upto t.val 6 + (z t.val 6 + 2 ^ 64 * z t.val 7 + 2 ^ 128 * z t.val 8 + 2 ^ 192 * h3.val) * (2 ^ 128 + 2 ^ 96 - 2 ^ 32 + 1) + 2 ^ 192 * bias.val ⦄ := by
  unfold p384.fold
  step*
  rename_i bw _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have l2 : s2.length = t.length := by simp [s2_post]
  have g (j) : z t2.val j = if j = 5 then i21.val else z t1.val j := by rw [t2_post, Slice.set_val_eq, z_set _ _ _ _ (by scalar_tac)]; rfl
  have g2 (j) : z s2.val j = if j = 0 then i12.val else z t.val j := by rw [s2_post, Slice.set_val_eq, z_set _ _ _ _ (by scalar_tac)]; rfl
  have ga (j) : z a.val j = if j = 3 then i19.val else z f2.val j := by rw [a_post, Array.set_val_eq, z_set _ _ _ _ (by scalar_tac)]; rfl
  have gf2 (j) : z f2.val j = if j = 2 then i17.val else z f1.val j := by rw [f2_post, Array.set_val_eq, z_set _ _ _ _ (by scalar_tac)]; rfl
  have gf1 (j) : z f1.val j = if j = 1 then i14.val else z f.val j := by rw [f1_post, Array.set_val_eq, z_set _ _ _ _ (by scalar_tac)]; rfl
  refine ⟨by simp [t2_post, t1_post, l2], i21_post, fun k hk => by rw [g, if_neg (by omega), t1_post2 k (by omega), g2, if_neg (by omega)], ?_⟩
  rw [join _ _ _ _ i1_post i2_post] at i3_post
  rw [join _ _ _ _ i4_post i5_post] at i6_post
  rw [join _ _ _ _ i7_post i8_post] at i9_post
  rw [Nat.shiftLeft_eq, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits]] at i_post
  rw [num_all, num_upto _ _ (by scalar_tac), s_post] at s1_post1
  rw [num_all, s3_post, s4_post] at f_post1
  have w : i19.val = (i18.val + c3.val) % 2 ^ 64 := by rw [i19_post, core.num.U64.wrapping_add_val_eq]; simp [U64.size, U64.numBits]
  rw [t1_post2 5 (by omega), g2] at i20_post
  rw [gf1] at i15_post; rw [gf2, gf1] at i18_post
  simp only [Array.val_to_slice, Array.make_val, List.take, List.drop, num_cons, num_nil, upto, z_zero, g, g2, ga, gf2, gf1, show (5#usize : Usize).val = 5 from rfl, show (4#usize : Usize).val = 4 from rfl,
    show (0#u64 : U64).val = 0 from rfl, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, one_ne_zero, zero_ne_one, if_true, if_false, Nat.reduceMul, Nat.reduceAdd, pow_zero]
    at s1_post1 f_post1 t1_post3 i11_post i15_post i18_post i20_post ⊢
  have lt (x : U64) : x.val < 2 ^ 64 := z_lt [x] 0
  obtain ⟨e, b9⟩ := shifted (lt h0) (lt h1) (lt h2) ‹h3.val ≤ 1›
  rw [← i_post, ← i3_post, ← i6_post, ← i9_post] at e; rw [← i9_post] at b9
  obtain ⟨b0, b3⟩ := no_borrow (s0 := i10.val) (t0 := i12.val) (b := bw.val) (by omega) (lt _) i12_post ⟨lt i, lt i3, lt i6, b9⟩ ⟨z_lt f.val 0, z_lt f.val 1, z_lt f.val 2, z_lt f.val 3⟩
    (by zify at f_post1 ⊢; linear_combination f_post1)
  rw [Nat.mod_eq_of_lt (by omega)] at w
  rw [b0] at f_post1
  rw [← h0_post, ← h1_post, ← h2_post, show 2 ^ 128 + 2 ^ 96 - 2 ^ 32 + 1 = 2 ^ 128 + 1 + (2 ^ 64 - 1) * 2 ^ 32 by norm_num]
  rw [i11_post, i10_post] at i12_post1; rw [i13_post] at i14_post1; rw [i15_post, i16_post] at i17_post1; rw [i18_post] at w; rw [i20_post, top_post] at i21_post1
  zify at i12_post1 i14_post1 i17_post1 w i21_post1 e f_post1 t1_post3 s1_post1 ⊢
  linear_combination t1_post3 + 2 ^ 320 * i21_post1 + s1_post1 + i12_post1 + 2 ^ 64 * f_post1 + 2 ^ 128 * i14_post1 + 2 ^ 192 * i17_post1 + 2 ^ 256 * w + (2 ^ 64 - 1) * e

@[step] theorem add_p_spec (t : Slice U64) (mask : U64) (h : 6 ≤ t.length) (m : mask.val = 0 ∨ mask.val = 2 ^ 64 - 1) :
    p384.add_p t mask ⦃ r => num r.val = (upto t.val 6 + if mask.val = 0 then 0 else params384.p) % 2 ^ 384 ⦄ := by
  unfold p384.add_p arch.opaque
  step*
  have := num_lt a.val
  rw [num_upto _ _ (by scalar_tac), s_post] at a_post1
  rw [Nat.shiftLeft_eq, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits]] at i1_post i2_post
  rw [Nat.shiftRight_eq_div_pow] at i_post
  simp only [Array.val_to_slice, Array.make_val, List.take, num_cons, num_nil, Array.property, show (6#usize : Usize).val = 6 from rfl, p_eq] at *
  rcases m with m | m <;> rw [m] at i_post i1_post i2_post <;> simp only [m, i_post, i1_post, i2_post] at a_post1 ⊢ <;> norm_num at a_post1 this ⊢ <;> omega

theorem upto_lt (l) : ∀ n, upto l n < 2 ^ (64 * n)
  | 0 => by simp [upto]
  | n + 1 => by have := upto_lt l n; have := z_lt l n; rw [upto, Nat.mul_succ, pow_add]; nlinarith

theorem mask_val (a b : U64) (ha : a.val ≤ b.val) (hb : b.val ≤ 1) : (core.num.U64.wrapping_sub a b).val = if a.val = b.val then 0 else 2 ^ 64 - 1 := by
  rw [core.num.U64.wrapping_sub_val_eq, show UScalar.size .U64 = 2 ^ 64 by simp [U64.size, U64.numBits]]
  split <;> omega

@[step] theorem reduce_spec (t : Std.Array U64 12#usize) : p384.reduce t ⦃ r => num r.val = num t.val % params384.p ⦄ := by
  unfold p384.reduce
  step*
  · rw [i_post, mask_val _ _ c1_post1 le_rfl]; split <;> simp
  have l := t.property
  have a (j) : z s.val j = z t.val (3 + j) := by simp [z, s_post]
  have b (j) (h : j < 12) : z s2.val j = if j < 3 then z t.val j else z s1.val (j - 3) := by
    rw [s2_post, s_post2]; unfold z; split <;> simp_lists
  have d : s4.val = s3.val := by
    rw [s4_post, to_slice_mut_back_post, Array.val_to_slice, Array.from_slice_val _ _ (by scalar_tac)]
  have m : (i.val = 0) = (c1.val = 1) := by rw [i_post, mask_val _ _ c1_post1 le_rfl]; split <;> simp_all
  have := z_lt s2.val 6; have := z_lt s2.val 7; have := z_lt s2.val 8
  simp only [m] at r_post
  rw [r_post, d, folded (δ := 2 ^ 128 + 2 ^ 96 - 2 ^ 32 + 1) (lo := upto t.val 9) (H := z t.val 9 + 2 ^ 64 * z t.val 10 + 2 ^ 128 * z t.val 11) (by rw [p_eq]; norm_num) (by norm_num) ?_
    (by simpa only [mul_zero, add_zero] using c1_post3) (upto_lt _ 6) (upto_lt _ 6) (by omega) c1_post1, num_all]
  · congr 1; simp only [upto, show (12#usize : Usize).val = 12 from rfl]; ring
  · generalize 2 ^ 128 + 2 ^ 96 - 2 ^ 32 + 1 = δ at *
    simp only [upto, a, b, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, if_true, if_false] at c_post3 ⊢
    zify at c_post3 ⊢
    linear_combination 2 ^ 192 * c_post3

end NistP.Small.Aeneas.F384
