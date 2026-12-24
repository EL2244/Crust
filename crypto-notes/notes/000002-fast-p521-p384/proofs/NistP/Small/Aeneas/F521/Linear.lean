import NistP.Small.Aeneas.F521.Lib
/-! # Sums, differences, and the canonical form -/
namespace NistP.Small.Aeneas.F521
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.Limbs fastp.p521.ElementP5219
attribute [local step] index_z slice_z
set_option exponentiation.threshold 600

theorem p_eq : (params521.p : ℤ) = 2 ^ 521 - 1 := by decide +kernel
theorem cast_eq {x y : ℤ} (k : ℤ) (h : x = y + k * (2 ^ 521 - 1)) : (x : ZMod params521.p) = y := by
  rw [h, ← p_eq]; simp
theorem val9_eq (x : ℕ → ℤ) : val9 x = x 0 + x 1 * 2 ^ 58 + x 2 * 2 ^ 116 + x 3 * 2 ^ 174 + x 4 * 2 ^ 232 + x 5 * 2 ^ 290 + x 6 * 2 ^ 348 + x 7 * 2 ^ 406 + x 8 * 2 ^ 464 := by
  simp [val9, valAt, sumTo]
theorem most_seven {i} (h : i < 9) : most 7 i ≤ 8 * (2 ^ wd i - 1) ∧ 2 ^ wd i ≤ (2 : ℤ) ^ 58 ∧ 2 ^ wd i + 15 ≤ most 1 i := by revert i; decide +kernel
theorem most_wide {i} (h : i < 9) : most 14 i ≤ 15 * 2 ^ wd i ∧ 2 ^ wd i + 22 ≤ most 1 i := by revert i; decide +kernel
theorem mask_z {m : U64} {i} (h : m.val = 2 ^ (58 - i / 8) - 1) : (m.val : ℤ) = 2 ^ wd i - 1 := by
  rw [h, Nat.cast_sub Nat.one_le_two_pow]; simp [wd]
theorem and_mask (t : U64) {m : U64} {i} (h : m.val = 2 ^ (58 - i / 8) - 1) : ((t &&& m).val : ℤ) = t.val % 2 ^ wd i := by
  rw [UScalar.val_and, h, Nat.and_two_pow_sub_one_eq_mod]; simp [wd]

theorem add_spec (a b : Nine) (c d u v) (hc : 1 ≤ c) (hd : 1 ≤ d) (h : c + d ≤ 14) (ha : format521.rep c (wl a.val) u) (hb : format521.rep d (wl b.val) v) :
    p521.P521.Insts.FastpWordsElement9.add a b ⦃ r => format521.rep (c + d) (wl r.val) (u + v) ⦄ := by
  rw [rep_iff] at ha hb
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨hb, rfl⟩ := hb
  have sum (i) : most c i + most d i = most (c + d) i ∧ most (c + d) i < 2 ^ 64 := by
    simp only [most, if_neg (show c ≠ 0 by omega), if_neg (show d ≠ 0 by omega), if_neg (show c + d ≠ 0 by omega)]
    split <;> omega
  apply spec_mono (array64 _ _ _ (fun j v => v = z a.val j + z b.val j) fun i hi => ?_)
  · intro r hr
    refine rep_iff.2 ⟨fun i hi => by have := ha i hi; have := hb i hi; have := sum i; have := hr i hi; omega, ?_⟩
    rw [val9_congr hr, ← Int.cast_add]; exact congrArg _ (valAt_add ..)
  · simp only [add.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call]
    have := ha _ hi; have := hb _ hi; have := sum i.val
    step as ⟨x, hx⟩; step as ⟨y, hy⟩; step as ⟨s, hs⟩
    omega

theorem sub_spec (a b : Nine) (u v) (ha : format521.rep 14 (wl a.val) u) (hb : format521.rep 7 (wl b.val) v) :
    p521.P521.Insts.FastpWordsElement9.sub a b ⦃ r => format521.rep 1 (wl r.val) (u - v) ⦄ := by
  rw [rep_iff] at ha hb
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨hb, rfl⟩ := hb
  unfold p521.P521.Insts.FastpWordsElement9.sub
  apply spec_bind (array64 _ _ _ (fun j v => v = z a.val j + 8 * (2 ^ wd j - 1) - z b.val j) fun i hi => ?_); swap
  · simp only [sub.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call]
    have := ha _ hi; have := hb _ hi; have := most_seven hi; have := most_wide hi
    step as ⟨x, hx⟩; step as ⟨m, hm⟩
    replace hm := mask_z hm
    step as ⟨e, he⟩; step as ⟨s, hs⟩; step as ⟨y, hy⟩; step as ⟨t, ht, ht'⟩
    omega
  intro t ht
  replace ht : ∀ j < 9, z t.val j = z a.val j + 8 * (2 ^ wd j - 1) - z b.val j := ht
  have small (j) (hj : j < 9) : 0 ≤ z t.val j / 2 ^ wd j ∧ z t.val j / 2 ^ wd j ≤ 22 := by
    have := ha j hj; have := most_wide hj; have := z_nonneg b.val j; have := ht j hj
    exact ⟨Int.ediv_nonneg (z_nonneg ..) (by positivity), Int.le_of_lt_add_one (Int.ediv_lt_of_lt_mul (by positivity) (by omega))⟩
  have bound (j) (hj : j < 9) : parCarry 1 9 wd (z t.val) j ≤ most 1 j := by
    have := Int.emod_lt_of_pos (z t.val j) (show 0 < (2 : ℤ) ^ wd j by positivity)
    have := most_wide hj; have := small 8 (by omega); have := small (j - 1) (by omega)
    unfold parCarry; split <;> [simp only [one_mul, Nat.add_one_sub_one]; skip] <;> omega
  apply spec_mono (array64 _ _ _ (fun j v => v = parCarry 1 9 wd (z t.val) j) fun i hi => ?_)
  · intro r hr
    refine rep_iff.2 ⟨fun i hi => hr i hi ▸ bound i hi, ?_⟩
    have e : val9 (parCarry 1 9 wd (z t.val)) ≡ val9 (z t.val) [ZMOD params521.p] := parCarry_modEq (L := 9) layout (by omega) (by decide +kernel) _
    rw [val9_congr hr, (ZMod.intCast_eq_intCast_iff _ _ _).2 e, val9_congr ht, ← Int.cast_sub]
    exact cast_eq 8 (by simp only [val9_eq, wd]; ring)
  · simp only [sub.closure_1.Insts.CoreOpsFunctionFnTupleUsizeU64.call]
    replace hi : i.val < 9 := hi
    have hb := bound _ hi
    have : most 1 i.val < 2 ^ 64 := by unfold most; split <;> [omega; split] <;> omega
    step as ⟨x, hx⟩; step as ⟨m, hm⟩; step as ⟨l, hl⟩; step as ⟨k, hk⟩; step as ⟨k', hk'⟩; step as ⟨y, hy⟩; step as ⟨o, ho⟩
    have ho' : o.val = if i.val = 0 then 1 else 0 := by
      rw [ho]; by_cases q : i = 0#usize
      · simp [q]
      · simp [q]; scalar_tac
    have : o.val ≤ 1 := by split at ho' <;> omega
    step as ⟨s, hs, hs'⟩; step as ⟨c, hc⟩
    have e : (l.val : ℤ) + c.val = parCarry 1 9 wd (z t.val) i.val := by
      rw [hl, and_mask x hm, hx, hc, Nat.shiftRight_eq_div_pow, parCarry]
      push_cast; rw [hy]
      split <;> rename_i q
      · rw [show k'.val = 8 by omega, show s.val = wd 8 by simp [wd, q] at *; omega, one_mul]
      · rw [show k'.val = i.val - 1 by omega, show s.val = wd (i.val - 1) by simp only [wd, if_neg q] at *; omega]
    step as ⟨r, hr⟩
    omega

theorem negate_spec (a : Nine) (mask : U64) (u) (hm : mask.val = 0 ∨ mask.val = ones) (ha : format521.rep 0 (wl a.val) u) :
    p521.P521.Insts.FastpWordsEntry9.negate a mask ⦃ r => format521.rep 0 (wl r.val) (if mask.val = 0 then u else -u) ⦄ := by
  rw [rep_iff] at ha
  obtain ⟨ha, rfl⟩ := ha
  replace ha : ∀ i < 9, z a.val i ≤ 2 ^ wd i - 1 := ha
  apply spec_mono (array64 _ _ _ (fun j v => v = if mask.val = 0 then z a.val j else 2 ^ wd j - 1 - z a.val j) fun i hi => ?_)
  · intro r hr
    refine rep_iff.2 ⟨fun i hi => ?_, ?_⟩
    · have := ha i hi; have := z_nonneg a.val i; rw [hr i hi, show most 0 i = 2 ^ wd i - 1 from rfl]; split <;> omega
    · rw [val9_congr hr]; split
      · rfl
      · rw [← Int.cast_neg]; exact cast_eq 1 (by simp only [val9_eq, wd]; ring)
  · simp only [p521.EntryP5219.negate.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call]
    have := ha _ hi
    step as ⟨x, hx⟩; step as ⟨m, hk⟩; step as ⟨l, hl⟩
    rw [UScalar.val_xor, hl, UScalar.val_and, ← hx]
    rcases hm with e | e
    · simp [e]
    · have lt : x.val < 2 ^ wd i.val := by zify; omega
      have hw : wd i.val ≤ 64 := by unfold wd; omega
      rw [if_neg (by rw [e]; decide), e, hk, ones, Nat.and_two_pow_sub_one_eq_mod, show 58 - i.val / 8 = wd i.val from rfl]
      have : x.val ^^^ (2 ^ 64 - 1) % 2 ^ wd i.val = 2 ^ wd i.val - (x.val + 1) := Nat.eq_of_testBit_eq fun j => by
        rw [Nat.testBit_two_pow_sub_succ lt, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
        by_cases q : j < wd i.val
        · simp [q, show j < 64 by omega]
        · simp [q, Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_of_not_lt q)))]
      rw [this, Nat.cast_sub lt]; push_cast; ring

theorem ripple_spec (x : Nine) (c : U64) (hx : ∀ i < 9, z x.val i ≤ 2 ^ 62) (hc : c.val ≤ 65) :
    p521.ripple x c ⦃ r => (∀ i < 9, z r.1.val i ≤ 2 ^ wd i - 1) ∧ r.2.val ≤ 64 ∧ val9 (z r.1.val) + r.2.val * 2 ^ 521 = val9 (z x.val) + c.val ⦄ := by
  unfold p521.ripple p521.ripple_loop
  apply loop.spec_decr_nat (fun s => 9 - s.1.start.val)
    (fun s => s.1.end = 9#usize ∧ s.1.start.val ≤ 9 ∧ s.2.1.val ≤ 65 - min s.1.start.val 1 ∧ (s.2.1.val : ℤ) = rippleIn wd (z x.val) c.val s.1.start.val ∧
      ∀ i < s.1.start.val, z s.2.2.val i = ripple wd (z x.val) c.val i)
  · rintro ⟨r, k, a⟩ ⟨he, hs, hk, hk', ha⟩
    simp only at he hs hk hk' ha
    unfold p521.ripple_loop.body
    step as ⟨o, r', h1, h2⟩
    split at h1
    · obtain ⟨rfl, h1⟩ := h1
      have h9 : r.start.val < 9 := by scalar_tac
      have := hx _ h9
      simp only
      step as ⟨u, hu⟩; step as ⟨t, ht⟩; step as ⟨q, hq⟩; step as ⟨s, hs', _⟩; step as ⟨k', hk1⟩; step as ⟨m, hm⟩; step as ⟨l, hl⟩; step as ⟨a', ha'⟩
      have ht' : t.val = k.val + u.val := by rw [ht, core.num.U64.wrapping_add_val_eq]; apply Nat.mod_eq_of_lt; simp [U64.size, U64.numBits]; omega
      have sw : s.val = wd r.start.val := by unfold wd; omega
      refine ⟨h2.trans he, by omega, ?_, ?_, fun i hi => ?_, by omega⟩
      · have : k'.val ≤ t.val / 2 ^ 57 := by rw [hk1, Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_left (Nat.pow_le_pow_right two_pos (by omega)) (by positivity)
        omega
      · rw [h1, rippleIn, hk1, Nat.shiftRight_eq_div_pow, ht', sw]; push_cast; rw [hu, hk', add_comm]
      · rw [ha', z_set _ _ _ (by scalar_tac)]
        split
        · subst i; rw [hl, and_mask t hm, ht', ripple]; push_cast; rw [hu, hk', add_comm]
        · exact ha i (by omega)
    · obtain ⟨rfl, h1⟩ := h1
      have e : r.start.val = 9 := by scalar_tac
      rw [e] at hk hk' ha
      refine (spec_ok _).2 ⟨fun i hi => ?_, hk, ?_⟩
      · have := ripple_range (w := wd) (z x.val) c.val i; rw [ha i hi]; omega
      · rw [val9_congr ha, hk']; exact valAt_ripple layout (z x.val) c.val 9
  · exact ⟨rfl, by simp, hc, rfl, nofun⟩

theorem val9_range {l : List U64} (h : ∀ i < 9, z l i ≤ 2 ^ wd i - 1) : 0 ≤ val9 (z l) ∧ val9 (z l) < 2 ^ 521 := by
  simp only [Nat.forall_lt_succ_right, wd] at h
  have n := z_nonneg l
  have := n 0; have := n 1; have := n 2; have := n 3; have := n 4; have := n 5; have := n 6; have := n 7; have := n 8
  rw [val9_eq]; norm_num at h ⊢; omega

theorem canonical_below (a : Nine) (u) (ha : format521.rep 7 (wl a.val) u) :
    p521.P521.Insts.FastpWordsEntry9.canonical a ⦃ r => format521.rep 0 (wl r.val) u ∧ val9 (z r.val) < params521.p ⦄ := by
  rw [rep_iff] at ha
  obtain ⟨ha, rfl⟩ := ha
  have wide {l : List U64} (h : ∀ i < 9, z l i ≤ 2 ^ wd i - 1) : ∀ i < 9, z l i ≤ 2 ^ 62 := fun i hi => by have := h i hi; have := most_seven hi; omega
  unfold p521.P521.Insts.FastpWordsEntry9.canonical
  apply spec_bind (ripple_spec a _ (fun i hi => by have := ha i hi; have := most_seven hi; omega) (by simp))
  rintro ⟨r, c⟩ ⟨r1, r2, r3⟩
  simp only at r1 r2 r3 ⊢
  step as ⟨k, hk⟩
  apply spec_bind (ripple_spec r k (wide r1) (by omega))
  rintro ⟨s, d⟩ ⟨s1, -, s3⟩
  simp only at s1 s3 ⊢
  have := val9_range r1; have := val9_range s1
  have d1 : d.val ≤ 1 := by omega
  step as ⟨e, he⟩
  apply spec_bind (ripple_spec r e (wide r1) (by omega))
  rintro ⟨t, f⟩ ⟨t1, -, t3⟩
  simp only at t1 t3 ⊢
  have := val9_range t1
  have fd : f.val = d.val := by omega
  refine (spec_ok _).2 ⟨rep_iff.2 ⟨t1, cast_eq (-c.val - d.val) ?_⟩, by rw [p_eq]; omega⟩
  simp at r3; omega

end NistP.Small.Aeneas.F521
