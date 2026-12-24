import Refine.Pingo.Proof.Fold.Maps
/-! # Limbs of 29 bits, their sums and their carries -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open field ControlFlow Scalar

/-- Limb l of a number. -/
def limbOf (n l : ℕ) : ℕ := n / 2 ^ (29 * l) % 2 ^ 29
theorem limbs_sum (n : ℕ) (h : n < 2 ^ 256) : ∑ l ∈ Finset.range 9, limbOf n l * 2 ^ (29 * l) = n := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, limbOf]
  omega
theorem limb_pick (w : List U64) (j : ℕ) (hj : j < 9) :
    ((w[29 * j / 64]!).val + (if 29 * j / 64 < 3 then (w[29 * j / 64 + 1]!).val else 0) * 2 ^ 64) / 2 ^ (29 * j % 64) % 2 ^ 29 =
      limbOf (Fd.low w 4) j := by
  rw [limbOf, Fd.low_four]
  have := Fd.lt64 w[0]!; have := Fd.lt64 w[1]!; have := Fd.lt64 w[2]!; have := Fd.lt64 w[3]!
  interval_cases j <;> simp only [Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceLT, if_true, if_false] <;> omega
theorem next_lt {N d P : ℕ} (hN : N < P) (hd : d < 2 ^ 29) : N + d * P < P * 2 ^ 29 := by nlinarith
theorem i128_and_low (x m : I128) (h : m.val = 2 ^ 29 - 1) : (x &&& m).val = x.val % 2 ^ 29 := by
  have hm : m.bv.toNat = 2 ^ 29 - 1 := by
    have h' : m.bv.toInt = 2 ^ 29 - 1 := by rw [IScalar.bv_toInt_eq, h]
    have : m.bv.toNat < 2 ^ 128 := m.bv.isLt
    rw [BitVec.toInt_eq_toNat_cond] at h'
    split_ifs at h' <;> omega
  have ha : (x.bv &&& m.bv).toNat = x.bv.toNat % 2 ^ 29 := by rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  show (x.bv &&& m.bv).toInt = x.bv.toInt % 2 ^ 29
  have : x.bv.toNat < 2 ^ 128 := x.bv.isLt
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [ha]; show _ < 2 ^ 128; omega), ha, BitVec.toInt_eq_toNat_cond]
  split_ifs
  · omega
  · show _ = (_ - ((2 ^ 128 : ℕ) : ℤ)) % _; omega
abbrev Sums := Std.Array (Std.Array I64 257#usize) 9#usize
def at2 (s : Sums) (l p : ℕ) : ℤ := ((s.val[l]!).val[p]!).val

theorem row_add (s : Sums) (row : Slice I32) (l : Usize) (x : I64) (hl : l.val < 9) (hr : row.length = 257)
    (h : ∀ p < 257, |at2 s l.val p + x.val * (row.val[p]!).val| < 2 ^ 63) (h' : ∀ p < 257, |x.val * (row.val[p]!).val| < 2 ^ 63) :
    relation.turn_loop0_loop0_loop0 ⟨0#usize, params.DIM⟩ s row l x ⦃ r => ∀ j < 9, ∀ p < 257,
      at2 r j p = at2 s j p + if j = l.val then x.val * (row.val[p]!).val else 0 ⦄ := by
  unfold relation.turn_loop0_loop0_loop0
  have n : params.DIM.val = 257 := by simp [params.DIM]
  refine index_loop _ (fun k (r : Sums) => ∀ j < 9, ∀ p < 257,
    at2 r j p = at2 s j p + if j = l.val ∧ p < k then x.val * (row.val[p]!).val else 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro p it it' r hp e hr'
    rw [n] at hp
    simp only [relation.turn_loop0_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    have vb : b.val = at2 s l.val p.val := by
      have := hr' _ hl _ hp
      rw [if_neg (by omega), add_zero] at this
      rw [← this, at2, hb, ha, getElem!_pos r.val, getElem!_pos]
    have vc : c = row.val[p.val]! := by rw [hc, getElem!_pos]
    have b1 := abs_lt.1 (h _ hp)
    have b2 := abs_lt.1 (h' _ hp)
    step as ⟨d, hd⟩
    have vd : d.val = c.val := by rw [hd]; simp
    step as ⟨f, hf⟩
    have vf : f.val = x.val * (row.val[p.val]!).val := by
      rw [hf, core.num.I64.wrapping_mul_val_eq, vd, vc]; exact Int.bmod_eq_of_le (by omega) (by omega)
    step as ⟨g, hg⟩
    have vg : g.val = at2 s l.val p.val + x.val * (row.val[p.val]!).val := by
      rw [hg, core.num.I64.wrapping_add_val_eq, vb, vf]; exact Int.bmod_eq_of_le (by omega) (by omega)
    step as ⟨a1, back, ha1, hback⟩
    step as ⟨a2, ha2⟩
    refine ⟨_, rfl, fun j hj q hq => ?_⟩
    have old := hr' j hj q hq
    subst hback
    by_cases c1 : j = l.val
    · subst c1
      rw [at2, Array.set_val_eq, getElem!_pos (r.val.set _ _) _ (by simp; omega), List.getElem_set_self, ha2, Array.set_val_eq,
        getElem!_pos _ _ (by simp; omega), List.getElem_set]
      split_ifs with c2 c3 c3 <;> try omega
      · rw [vg, c2]
      all_goals rw [at2, getElem!_pos r.val _ (by simp; omega), ← ha1, getElem!_pos _ _ (by simp; omega)] at old
      · rw [old, if_pos (by omega)]
      · rw [old, if_neg (by omega)]
    · rw [if_neg (by omega)] at old ⊢
      rw [← old, at2, at2, Array.set_val_eq, getElem!_pos (r.val.set _ _) _ (by simp; omega), List.getElem_set_ne (Ne.symm c1),
        getElem!_pos r.val]
  · intro it it' r e hr'
    simp only [relation.turn_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun j hj p hp => by rw [hr' j hj p hp, n]; simp [hp]⟩

theorem limbs_add (s : Sums) (w : Fe) (row : Slice I32) (hr : row.length = 257) (hm : ∀ p < 257, |(row.val[p]!).val| < 2 ^ 25)
    (h : ∀ l < 9, ∀ p < 257, |at2 s l p| ≤ 256 * 2 ^ 54) :
    relation.turn_loop0_loop0 ⟨0#usize, relation.LIMBS⟩ s w row ⦃ r => ∀ j < 9, ∀ p < 257,
      at2 r j p = at2 s j p + limbOf (whole w) j * (row.val[p]!).val ⦄ := by
  unfold relation.turn_loop0_loop0
  have n : relation.LIMBS.val = 9 := by simp [relation.LIMBS]
  have n' : relation.LIMB.val = 29 := by simp [relation.LIMB]
  refine index_loop _ (fun k (r : Sums) => ∀ j < 9, ∀ p < 257,
    at2 r j p = at2 s j p + if j < k then limbOf (whole w) j * (row.val[p]!).val else 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro l it it' r hl e hr'
    rw [n] at hl
    simp only [relation.turn_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨k, hk⟩
    step as ⟨i1, hi1⟩
    step as ⟨o, ho⟩
    rw [n'] at hi hi1
    step as ⟨a, ha⟩
    step as ⟨a', ha'⟩
    refine spec_bind (Pₘ := fun b => b.val = (if k.val < 3 then (w.val[k.val + 1]!).val else 0) * 2 ^ 64) ?_ fun b hb => ?_
    · split
      · rename_i c
        have c : k.val < 3 := by simpa using c
        step as ⟨k1, e1⟩
        step as ⟨b, hb⟩
        step as ⟨b', hb'⟩
        step as ⟨b2, hb2, _⟩
        have := Fd.lt64 b
        rw [hb2, if_pos c, hb', Fd.c128, ← e1, ← Fd.bang w _ (by simp; omega), ← hb, Nat.shiftLeft_eq, U128.size, U128.numBits]
        exact Nat.mod_eq_of_lt (by show _ < 2 ^ 128; omega)
      · rename_i c
        have c : ¬ k.val < 3 := by simpa using c
        simp [c]
    step as ⟨pr, hpr, _⟩
    have vp : pr.val = (w.val[k.val]!).val + (if k.val < 3 then (w.val[k.val + 1]!).val else 0) * 2 ^ 64 := by
      rw [hpr, or_high (by rw [ha', Fd.c128]; exact Fd.lt64 a) hb, ha', Fd.c128, ha, Fd.bang]
    step as ⟨u, hu, _⟩
    step as ⟨u1, hu1⟩
    step as ⟨m, hm1, _⟩
    have vm : m.val = 2 ^ 29 := by rw [hm1, n']; simp [I32.size, I32.numBits]; rfl
    step as ⟨m1, hm2⟩
    step as ⟨x, hx, _⟩
    step as ⟨x1, hx1⟩
    have vx : x1.val = limbOf (whole w) l.val := by
      have d : (2 : ℤ) ^ 29 ∣ ((2 ^ 32 : ℕ) : ℤ) := by norm_num
      rw [hx1, show (IScalar.cast .I64 x).val = x.val by simp, hx, i32_and_low (k := 29) _ _ (by norm_num) (by rw [hm2, vm]), hu1,
        UScalar.hcast_val_eq, ← Int.emod_emod_of_dvd _ d, show IScalarTy.I32.numBits = 32 from rfl, Int.bmod_emod, Int.emod_emod_of_dvd _ d, hu, vp,
        ho, hi1, hk, hi, Fd.whole_eq, Nat.shiftRight_eq_div_pow, ← limb_pick _ _ hl]
      rfl
    have bx : 0 ≤ x1.val ∧ x1.val < 2 ^ 29 := by rw [vx, limbOf]; omega
    have bp : ∀ p < 257, |x1.val * (row.val[p]!).val| ≤ 2 ^ 54 := fun p hp => by
      rw [abs_mul, abs_of_nonneg bx.1]; have := hm p hp; nlinarith [abs_nonneg (row.val[p]!).val]
    step with row_add r row l x1 hl hr (fun p hp => by
      have e := hr' _ hl _ hp; rw [if_neg (by omega), add_zero] at e
      have := abs_add_le (at2 s l.val p) (x1.val * (row.val[p]!).val); have := h _ hl _ hp; have := bp p hp
      rw [e]; omega) (fun p hp => by have := bp p hp; omega) as ⟨r1, hr1⟩
    refine ⟨_, rfl, fun j hj p hp => ?_⟩
    rw [hr1 j hj p hp, hr' j hj p hp, vx]
    split_ifs with c1 c2 c3 <;> first | omega | simp_all
  · intro it it' r e hr'
    simp only [relation.turn_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun j hj p hp => by rw [hr' j hj p hp, n, if_pos hj]⟩

theorem word_or (N D k j : ℕ) : (N ||| D * 2 ^ (64 * k)) / 2 ^ (64 * j) % 2 ^ 64 = N / 2 ^ (64 * j) % 2 ^ 64 |||
    if j = k then D % 2 ^ 64 else if j = k + 1 then D / 2 ^ 64 % 2 ^ 64 else if j < k then 0 else D / 2 ^ (64 * (j - k)) % 2 ^ 64 := by
  rw [Nat.or_div_two_pow, Nat.or_mod_two_pow]
  congr 1
  have up : k ≤ j → D * 2 ^ (64 * k) / 2 ^ (64 * j) = D / 2 ^ (64 * (j - k)) := fun c => by
    rw [show 64 * j = 64 * (j - k) + 64 * k by omega, pow_add, Nat.mul_div_mul_right _ _ (by positivity)]
  split_ifs with c1 c2 c3
  · rw [up c1.ge, c1]; simp
  · rw [up (by omega), c2]; simp
  · rw [show 64 * k = 64 + 64 * (k - j - 1) + 64 * j by omega, pow_add, ← mul_assoc, Nat.mul_div_cancel _ (by positivity), pow_add]
    simp [Nat.mul_mod]
  · rw [up (by omega)]

theorem carry_spec (s : Sums) (p : Usize) (hp : p.val < 257) :
    relation.turn_loop1_loop0 ⟨0#usize, relation.LIMBS⟩ s p (Array.repeat 8#usize 0#u64) 0#i128 ⦃ w c => |c.val| < 2 ^ 40 ∧
      (Fd.low w.val 8 : ℤ) + c.val * 2 ^ 261 = ∑ l ∈ Finset.range 9, at2 s l p.val * 2 ^ (29 * l) ⦄ := by
  unfold relation.turn_loop1_loop0
  have n : relation.LIMBS.val = 9 := by simp [relation.LIMBS]
  have n' : relation.LIMB.val = 29 := by simp [relation.LIMB]
  refine index_loop _ (fun k (r : Std.Array U64 8#usize × I128) => |r.2.val| < 2 ^ 40 ∧ ∃ N : ℕ, N < 2 ^ (29 * k) ∧
    (∀ j < 8, (r.1.val[j]!).val = N / 2 ^ (64 * j) % 2 ^ 64) ∧
    (N : ℤ) + r.2.val * 2 ^ (29 * k) = ∑ l ∈ Finset.range k, at2 s l p.val * 2 ^ (29 * l)) _ _ _ _ (by simp)
    ⟨by simp, 0, by simp, fun j _ => by rw [Fd.zero_bang]; simp, by simp⟩ ?_ ?_
  · rintro l it it' ⟨w, c⟩ hl e ⟨hc, N, hN, hw, hs⟩
    dsimp only at hc hw hs
    rw [n] at hl
    simp only [relation.turn_loop1_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have vb : b.val = at2 s l.val p.val := by rw [at2, hb, ha, getElem!_pos s.val, getElem!_pos]
    have bb : -2 ^ 63 ≤ b.val ∧ b.val < 2 ^ 63 := b.hBounds
    have := abs_lt.1 hc
    step as ⟨b1, hb1⟩
    have vb1 : b1.val = b.val := by rw [hb1]; simp
    step as ⟨c1, hc1⟩
    step as ⟨m, hm, _⟩
    have vm : m.val = 2 ^ 29 := by rw [hm, n']; simp [I128.size, I128.numBits]; rfl
    step as ⟨m1, hm1⟩
    step as ⟨d, hd, _⟩
    rw [i128_and_low _ _ (by rw [hm1, vm])] at hd
    step as ⟨d1, hd1⟩
    have vd : (d1.val : ℤ) = c1.val % 2 ^ 29 := by
      rw [hd1, IScalar.hcast_val_eq, hd]; show ((_ % 2 ^ 128 : ℤ).toNat : ℤ) = _; omega
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    step as ⟨g, hg, _⟩
    have i7l : 2 ^ i7.val ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have d1l : d1.val < 2 ^ 29 := by omega
    have gl : d1.val * 2 ^ i7.val < 2 ^ 29 * 2 ^ 63 := Nat.mul_lt_mul_of_lt_of_le d1l i7l (by norm_num)
    have vg : g.val = d1.val * 2 ^ i7.val := by
      rw [hg, Nat.shiftLeft_eq, U128.size, U128.numBits]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 128; omega)
    step as ⟨g0, hg0⟩
    step as ⟨i9, h9⟩
    step as ⟨k, hk⟩
    rw [n'] at h6 h9
    step as ⟨x, hx⟩
    step as ⟨x1, hx1, _⟩
    step as ⟨w1, hw1⟩
    step as ⟨g1, hg1, _⟩
    step as ⟨g2, hg2⟩
    step as ⟨i15, h15⟩
    step as ⟨i16, h16⟩
    rw [n'] at h15
    step as ⟨k1, hk1⟩
    step as ⟨y, hy⟩
    step as ⟨y1, hy1, _⟩
    step as ⟨w2, hw2⟩
    step as ⟨c2, hc2, _⟩
    rw [n', shr_eq] at hc2
    have sum : N ||| g.val * 2 ^ (64 * k.val) = N + d1.val * 2 ^ (29 * l.val) := by
      rw [vg, mul_assoc, ← pow_add, show i7.val + 64 * k.val = 29 * l.val by omega, Nat.or_comm, Nat.mul_comm,
        ← Nat.two_pow_add_eq_or_of_lt hN, Nat.add_comm]
    refine ⟨_, rfl, by dsimp only; rw [abs_lt]; omega, N + d1.val * 2 ^ (29 * l.val), ?_, fun j hj => ?_, ?_⟩
    · rw [Nat.mul_succ, pow_add]; exact next_lt hN d1l
    · have e1 : k1.val = k.val + 1 := by omega
      dsimp only
      rw [← sum, word_or, ← hw j hj, hw2, Array.set_val_eq]
      by_cases c1 : j = k.val
      · rw [Fd.set_ne _ _ (by omega), hw1, Array.set_val_eq, c1, Fd.set_eq _ _ (by simp; omega), if_pos rfl, hx1, UScalar.val_or, hx,
          Fd.bang, hg0, Fd.c64]
      rw [if_neg c1]
      by_cases c2 : j = k.val + 1
      · rw [c2, ← e1, Fd.set_eq _ _ (by simp; omega), if_pos rfl, hy1, UScalar.val_or, hy, Fd.bang, hw1, Array.set_val_eq,
          Fd.set_ne _ _ (by omega), hg2, Fd.c64, hg1, Nat.shiftRight_eq_div_pow]
      rw [if_neg c2, Fd.set_ne _ _ (by omega), hw1, Array.set_val_eq, Fd.set_ne _ _ c1]
      split_ifs
      · simp
      · rw [Nat.div_eq_of_lt (lt_of_lt_of_le (vg ▸ gl) ((pow_add 2 29 63).ge.trans (Nat.pow_le_pow_right (by norm_num) (by omega))))]; simp
    · dsimp only
      rw [Finset.sum_range_succ, ← hs, ← vb, ← vb1, hc2, Nat.mul_succ, pow_add]
      have := Int.emod_add_mul_ediv c1.val (2 ^ 29)
      rw [← vd] at this
      generalize c1.val / 2 ^ 29 = u at this ⊢
      push_cast
      linear_combination (2 ^ (29 * l.val)) * this + (2 ^ (29 * l.val)) * hc1
  · rintro it it' ⟨w, c⟩ e ⟨hc, N, hN, hw, hs⟩
    simp only [relation.turn_loop1_loop0.body, e, bind_tc_ok]
    rw [n] at hN hs
    refine (spec_ok _).2 ⟨_, rfl, hc, ?_⟩
    rw [← hs]
    congr 2
    simp only [Fd.low, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    dsimp only at hw
    rw [hw 0 (by omega), hw 1 (by omega), hw 2 (by omega), hw 3 (by omega), hw 4 (by omega), hw 5 (by omega), hw 6 (by omega), hw 7 (by omega)]
    omega

end Refine.Pingo
