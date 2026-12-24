import Refine.Glaze.Proof.Fixed.Words
/-! # Fixed-point quotients and roots -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

open Rust.Scalar ControlFlow Fx
namespace Fx
/-- One turn of long division. -/
def turn (lo d : ℕ) (s : ℕ × ℕ) (i : ℕ) : ℕ × ℕ :=
  let r := 2 * s.1 + lo / 2 ^ i % 2
  if d ≤ r then ((r - d) % 2 ^ 128, (2 * s.2 + 1) % 2 ^ 128) else (r, 2 * s.2 % 2 ^ 128)
theorem longDiv_turn (hi lo d : ℕ) : longDiv hi lo d = ((List.range 128).reverse.foldl (turn lo d) (hi, 0)).2 := rfl
theorem turns_succ (lo d k : ℕ) (s : ℕ × ℕ) :
    (List.range (k + 1)).reverse.foldl (turn lo d) s = (List.range k).reverse.foldl (turn lo d) (turn lo d s k) := by
  rw [List.range_succ, List.reverse_append]; rfl
theorem turns_eq (lo d : ℕ) (hd : d < 2 ^ 128) : ∀ (k r x N : ℕ), k ≤ 128 → r < d → x < 2 ^ (128 - k) → N = x * d + r →
    ((List.range k).reverse.foldl (turn lo d) (r, x)).2 = (N * 2 ^ k + lo % 2 ^ k) / d
  | 0, r, x, N, _, hr, _, e => by
    simp only [List.range_zero, List.reverse_nil, List.foldl_nil, pow_zero, Nat.mod_one, mul_one, add_zero, e]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
  | k + 1, r, x, N, hk, hr, hx, e => by
    have p : 2 ^ (128 - k) = 2 * 2 ^ (128 - (k + 1)) := by rw [← pow_succ']; congr 1; omega
    have p' : 2 ^ (128 - k) ≤ 2 ^ 128 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have m : lo % 2 ^ (k + 1) = lo / 2 ^ k % 2 * 2 ^ k + lo % 2 ^ k := by rw [pow_succ, Nat.mod_mul]; ring
    have w : N * 2 ^ (k + 1) + lo % 2 ^ (k + 1) = (2 * N + lo / 2 ^ k % 2) * 2 ^ k + lo % 2 ^ k := by rw [m]; ring
    rw [turns_succ, w]
    have b : lo / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by norm_num)
    unfold turn
    dsimp only
    generalize lo / 2 ^ k % 2 = β at *
    split
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      refine turns_eq lo d hd k _ _ _ (by omega) (by omega) (by omega) ?_
      rw [e, Nat.add_mul, Nat.mul_assoc]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      refine turns_eq lo d hd k _ _ _ (by omega) (by omega) (by omega) ?_
      rw [e, Nat.mul_assoc]; omega
end Fx
theorem longDiv_eq {hi lo d : ℕ} (h : hi < d) (hd : d < 2 ^ 128) (hlo : lo < 2 ^ 128) :
    longDiv hi lo d = (hi * 2 ^ 128 + lo) / d := by
  rw [longDiv_turn, turns_eq lo d hd 128 hi 0 hi le_rfl h (by simp) (by simp), Nat.mod_eq_of_lt hlo]
theorem wide_div_any (hi lo d : U128) : fixed.wide_div hi lo d ⦃ r => r.val = longDiv hi.val lo.val d.val ⦄ := by
  unfold fixed.wide_div fixed.wide_div_loop
  simp only [core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default, bind_tc_ok]
  have h0 := (longDiv_turn hi.val lo.val d.val).symm
  generalize longDiv hi.val lo.val d.val = T at h0 ⊢
  refine down_loop _ (fun k (s : U128 × U128) => ((List.range k).reverse.foldl (turn lo.val d.val) (s.1.val, s.2.val)).2 = T)
    _ _ ?_ ?_ ?_
  · generalize List.range 128 = L at h0 ⊢
    exact h0
  · rintro i k it it' ⟨r, x⟩ ei hk e h
    simp only [fixed.wide_div_loop.body, e, bind_tc_ok, lift]
    have hr := lt128 r; have hd := lt128 d; have hx := lt128 x
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have v1 : i1.val = r.val / 2 ^ 127 := by rw [e1, Nat.shiftRight_eq_div_pow]
    have v2 : i2.val = r.val % 2 ^ 127 * 2 ^ 1 := by
      rw [e2, Nat.shiftLeft_eq]; simp only [U128.size, U128.numBits, UScalarTy.numBits]; omega
    have v3 : (i3 &&& 1#u128).val = lo.val / 2 ^ k % 2 := by
      rw [and_low (k := 1) rfl, e3, Nat.shiftRight_eq_div_pow, show i.val.toNat = k by omega, pow_one]
    have b : lo.val / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have v4 : (i2 ||| (i3 &&& 1#u128)).val = lo.val / 2 ^ k % 2 + r.val % 2 ^ 127 * 2 ^ 1 := by
      rw [UScalar.val_or, Nat.or_comm, ← UScalar.val_or, or_high (k := 1) (by omega) v2, v3]
    generalize i2 ||| (i3 &&& 1#u128) = r1 at v4 ⊢
    have o := (osub r1 d).2
    generalize core.num.U128.overflowing_sub r1 d = p at o ⊢
    obtain ⟨_, bo⟩ := p
    simp only [uncurry_apply_pair]
    step as ⟨take, ht⟩
    have ht : Mask take (d.val ≤ 2 * r.val + lo.val / 2 ^ k % 2) := ht.congr (by
      have : i1 = 1#u128 ↔ i1.val = 1 := ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq, this, o]; dsimp only at o; omega)
    step as ⟨i6, e6⟩
    have v6 : i6.val = x.val % 2 ^ 127 * 2 ^ 1 := by
      rw [e6, Nat.shiftLeft_eq]; simp only [U128.size, U128.numBits, UScalarTy.numBits]; omega
    have v7 := ht.and_left 1#u128
    have v5 := ht.and_right d
    refine ⟨_, rfl, ?_⟩
    rw [← h, turns_succ]
    refine congrArg (fun s => ((List.range k).reverse.foldl (turn lo.val d.val) s).2) ?_
    unfold turn
    dsimp only
    rw [wsub, v5, UScalar.val_or, Nat.or_comm, ← UScalar.val_or, or_high (k := 1) (by rw [v7]; split <;> simp) v6, v7, v4]
    split <;> refine Prod.ext ?_ ?_ <;> simp only [show (1#u128).val = 1 from rfl] <;> omega
  · rintro it it' ⟨r, x⟩ e h
    simp only [fixed.wide_div_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
theorem longDiv_lt (hi lo d : U128) : longDiv hi.val lo.val d.val < 2 ^ 128 := by
  obtain ⟨r, -, e⟩ := spec_imp_exists (wide_div_any hi lo d)
  exact e ▸ lt128 r
@[step] theorem wide_div_spec (hi lo d : U128) (h : hi.val < d.val) :
    fixed.wide_div hi lo d ⦃ r => r.val = (hi.val * 2 ^ 128 + lo.val) / d.val ⦄ :=
  spec_mono (wide_div_any hi lo d) fun _ e => e.trans (longDiv_eq h (lt128 d) (lt128 lo))

namespace Fx
theorem tdiv_abs (x y : ℤ) : x.tdiv y = x.sign * y.sign * (|x| / |y|) := by
  rw [← Int.sign_mul_abs x, ← Int.sign_mul_abs y]
  have hx := abs_nonneg x; have hy := abs_nonneg y
  generalize |x| = u at *; generalize |y| = v at *
  rcases x.sign_trichotomy with h | h | h <;> rcases y.sign_trichotomy with k | k | k <;>
    simp [h, k, Int.tdiv_eq_ediv_of_nonneg hx, abs_of_nonneg hx, abs_of_nonneg hy] <;>
    rcases hx.eq_or_lt with rfl | hu <;> rcases hy.eq_or_lt with rfl | hv <;> simp_all [Int.sign_eq_one_of_pos]
theorem quot_lt {N d hi lo : ℕ} (e : hi * 2 ^ 128 + lo = N) (hd : 0 < d) (h : N / d < 2 ^ 127) : hi < d := by
  rw [Nat.div_lt_iff_lt_mul hd] at h
  by_contra c
  have : d * 2 ^ 128 ≤ hi * 2 ^ 128 := Nat.mul_le_mul_right _ (by omega)
  omega
theorem abs_tdiv (x y : ℤ) (N d : ℕ) (hN : (N : ℤ) = |x|) (hd : (d : ℤ) = |y|) : |x.tdiv y| = (N / d : ℕ) := by
  rw [← Int.natCast_natAbs, Int.natAbs_tdiv, Int.natCast_inj]
  rw [← Int.natCast_natAbs, Int.natCast_inj] at hN hd
  rw [hN, hd]; rfl
theorem signed_div (x y : ℤ) (c : Prop) [Decidable c] (N d : ℕ) (hN : (N : ℤ) = |x|) (hd : (d : ℤ) = |y|) (hy : y ≠ 0)
    (hc : x ≠ 0 → (c ↔ ¬ (x < 0 ↔ y < 0))) : (if c then -((N / d : ℕ) : ℤ) else (N / d : ℕ)) = x.tdiv y := by
  rw [tdiv_abs, ← hN, ← hd, Int.natCast_div]
  rcases lt_trichotomy x 0 with h | h | h
  · rcases lt_or_gt_of_ne hy with k | k <;>
      simp [hc h.ne, h, k, k.not_gt, Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos]
  · obtain rfl : N = 0 := by rw [h] at hN; exact_mod_cast hN
    simp
  · rcases lt_or_gt_of_ne hy with k | k <;>
      simp [hc h.ne', h, k, k.not_gt, h.not_gt, Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos]
end Fx
@[step] theorem div_spec (a b : I128) (hb : b.val ≠ 0) (h : |(a.val * 2 ^ 64).tdiv b.val| < 2 ^ 127) :
    fixed.div a b ⦃ r => r.val = (a.val * 2 ^ 64).tdiv b.val ⦄ := by
  unfold fixed.div
  step as ⟨ma, na, a1, a2⟩
  step as ⟨mb, nb, b1, b2⟩
  step as ⟨i, e0⟩
  step as ⟨i1, e1⟩
  have hN : ((ma.val * 2 ^ 64 : ℕ) : ℤ) = |a.val * 2 ^ 64| := by push_cast; rw [abs_mul, a1]; norm_num
  have e : i.val * 2 ^ 128 + i1.val = ma.val * 2 ^ 64 := by
    rw [e0, e1, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; simp only [U128.size, U128.numBits, UScalarTy.numBits]; omega
  have h' := h
  rw [abs_tdiv _ _ _ _ hN b1] at h'
  have pos : 0 < mb.val := by have := abs_pos.2 hb; omega
  have lt := quot_lt e pos (by exact_mod_cast h')
  step as ⟨x, ex⟩
  simp only [lift, bind_tc_ok]
  refine spec_mono (join_spec _ _ (a2.xor b2)) fun r hr => ?_
  rw [hr, ex, e, signed_div _ _ _ _ _ hN b1 hb fun _ => by rw [show a.val * 2 ^ 64 < 0 ↔ a.val < 0 by omega], bmod128 h]
@[step] theorem mul_div_spec (a c d : I128) (hd : d.val ≠ 0) (h : |(a.val * c.val).tdiv d.val| < 2 ^ 127) :
    fixed.mul_div a c d ⦃ r => r.val = (a.val * c.val).tdiv d.val ⦄ := by
  unfold fixed.mul_div
  step as ⟨ma, na, a1, a2⟩
  step as ⟨mc, nc, c1, c2⟩
  step as ⟨md, nd, d1, d2⟩
  step as ⟨hi, lo, e⟩
  have hN : ((ma.val * mc.val : ℕ) : ℤ) = |a.val * c.val| := by push_cast; rw [abs_mul, a1, c1]
  have h' := h
  rw [abs_tdiv _ _ _ _ hN d1] at h'
  have pos : 0 < md.val := by have := abs_pos.2 hd; omega
  have lt := quot_lt e pos (by exact_mod_cast h')
  step as ⟨x, ex⟩
  simp only [lift, bind_tc_ok]
  refine spec_mono (join_spec _ _ ((a2.xor c2).xor d2)) fun r hr => ?_
  rw [hr, ex, e, signed_div _ _ _ _ _ hN d1 hd fun n => ?_, bmod128 h]
  have : a.val * c.val < 0 ↔ ¬ (a.val < 0 ↔ c.val < 0) := by
    obtain ⟨n1, n2⟩ := mul_ne_zero_iff.1 n
    rw [mul_neg_iff]; omega
  rw [this]

@[step] theorem isqrt_wide_spec (hi lo : U128) :
    fixed.isqrt_wide hi lo ⦃ r => r.val = Nat.sqrt (hi.val * 2 ^ 128 + lo.val) ⦄ := by
  unfold fixed.isqrt_wide fixed.isqrt_wide_loop
  simp only [core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default, bind_tc_ok]
  have h1 := lt128 hi; have h2 := lt128 lo
  generalize eN : hi.val * 2 ^ 128 + lo.val = N
  refine down_loop _ (fun k r => ∃ v, r.val = v * 2 ^ k ∧ r.val * r.val ≤ N ∧ N < (r.val + 2 ^ k) * (r.val + 2 ^ k)) _ _
    ⟨0, by simp, by simp, by simp; omega⟩ ?_ ?_
  · rintro i k it it' r ei hk e ⟨v, a1, a2, a3⟩
    simp only [fixed.isqrt_wide_loop.body, e, bind_tc_ok, lift]
    step as ⟨i1, e1⟩
    have v1 : i1.val = 2 ^ k := by
      rw [e1, Nat.shiftLeft_eq, show i.val.toNat = k by omega]
      simp only [U128.size, U128.numBits, UScalarTy.numBits]
      rw [one_mul]; exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hk)
    have up : ∀ y : U128, y.val < 2 ^ (k + 1) → (r ||| y).val = r.val + y.val := fun y hy => by
      rw [UScalar.val_or, Nat.or_comm, ← UScalar.val_or, or_high hy a1, a1, Nat.add_comm]
    have pk : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have vt := up i1 (by omega)
    step as ⟨th, tl, et⟩
    rw [vt, v1] at et
    have o1 := (osub lo tl).2
    have o2 := osub hi th
    generalize core.num.U128.overflowing_sub lo tl = p1 at o1 ⊢
    generalize core.num.U128.overflowing_sub hi th = p2 at o2 ⊢
    obtain ⟨_, low⟩ := p1
    obtain ⟨left, high⟩ := p2
    simp only [uncurry_apply_pair]
    have o3 := (osub left (UScalar.cast_fromBool .U128 low)).2
    rw [fromBool128] at o3
    generalize core.num.U128.overflowing_sub left _ = p3 at o3 ⊢
    obtain ⟨_, bo⟩ := p3
    simp only [uncurry_apply_pair]
    step as ⟨i3, e3⟩
    have v3 : i3.val = 2 ^ k := by rw [e3, ← e1, v1]
    step as ⟨m, hm⟩
    have h3 := lt128 th; have h4 := lt128 tl
    have hm : Mask m ((r.val + 2 ^ k) * (r.val + 2 ^ k) ≤ N) := hm.congr (by
      dsimp only at o1 o2 o3
      simp only [Bool.or_eq_true, decide_eq_true_eq, o3, o2.2, o2.1, o1, ← et, ← eN]
      split <;> omega)
    have v5 := hm.and_right i3
    refine ⟨_, rfl, ?_⟩
    rw [up _ (by rw [v5]; split <;> omega), v5, v3]
    split
    · refine ⟨2 * v + 1, by rw [a1]; ring, ‹_›, ?_⟩
      rwa [Nat.add_assoc, ← two_mul, ← pow_succ']
    · exact ⟨2 * v, by rw [a1]; ring, a2, by simp only [Nat.add_zero]; omega⟩
  · rintro it it' r e ⟨v, a1, a2, a3⟩
    simp only [fixed.isqrt_wide_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, Nat.eq_sqrt.2 ⟨a2, a3⟩⟩
@[step] theorem isqrt_spec (x : U128) : fixed.isqrt x ⦃ r => r.val = Nat.sqrt x.val ⦄ := by
  unfold fixed.isqrt
  exact spec_mono (isqrt_wide_spec _ _) fun r e => by simpa using e
theorem sq_take (l : List ℤ) (k : ℕ) : sq (l.take k) ≤ sq l := by
  conv_rhs => rw [← List.take_append_drop k l]
  simp only [sq, List.map_append, List.sum_append, le_add_iff_nonneg_right]
  exact List.sum_nonneg fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; positivity
@[step] theorem norm_spec (v : Slice I128) (h : sq (ints v.val) < 2 ^ 192) :
    fixed.norm v ⦃ r => r.val = Nat.sqrt ((sq (ints v.val)).toNat * 2 ^ 64) ⦄ := by
  unfold fixed.norm
  have sum : fixed.norm_loop ⟨0#usize, v.len⟩ v 0#u128 0#u128 ⦃ hi lo => ((hi.val * 2 ^ 128 + lo.val : ℕ) : ℤ) = sq (ints v.val) ⦄ := by
    unfold fixed.norm_loop
    refine index_loop _ (fun k s => ((s.1.val * 2 ^ 128 + s.2.val : ℕ) : ℤ) = sq ((ints v.val).take k)) _ _ _ _ (by simp)
      (by simp [sq]) ?_ ?_
    · rintro i it it' ⟨hi, lo⟩ hi' e a
      have hi' : i.val < v.val.length := by simpa using hi'
      simp only [fixed.norm_loop.body, e, bind_tc_ok, lift]
      step as ⟨x, ex⟩
      step as ⟨m, s, em, _⟩
      step as ⟨h', l, el⟩
      have next : sq ((ints v.val).take (i.val + 1)) = sq ((ints v.val).take i.val) + (m.val * m.val : ℕ) := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hi')]
        simp only [sq, List.map_append, List.sum_append, ints, List.getElem_map, ← ex, Option.toList_some, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        push_cast; rw [em, abs_mul_abs_self, pow_two]
      have le := sq_take (ints v.val) (i.val + 1)
      have o := oadd lo l
      generalize core.num.U128.overflowing_add lo l = p at o ⊢
      obtain ⟨sum, carry⟩ := p
      have c := fromBool128 carry
      have hm := max128
      have h1 := lt128 lo; have h2 := lt128 l
      dsimp only at a o
      simp only [uncurry_apply_pair]
      rw [next, ← a, ← el] at le
      have c' : (UScalar.cast_fromBool .U128 carry).val ≤ 1 := by split at c <;> omega
      step as ⟨i3, e3⟩
      step as ⟨hi1, e4⟩
      refine ⟨_, rfl, ?_⟩
      rw [next, ← a, ← el]
      show ((hi1.val * 2 ^ 128 + sum.val : ℕ) : ℤ) = _
      rw [← Nat.cast_add, Nat.cast_inj, e4, e3, c, o.1]
      clear le next a el h
      by_cases u : carry = true
      · have := o.2.1 u; rw [if_pos u]; omega
      · have := mt o.2.2 u; rw [if_neg u]; omega
    · rintro it it' ⟨hi, lo⟩ e a
      simp only [fixed.norm_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rwa [List.take_of_length_le (by simp)] at a
  step with sum as ⟨hi, lo, e⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  simp only [lift, bind_tc_ok]
  step as ⟨i4, e4⟩
  have h2 := lt128 lo
  have v1 : i1.val = hi.val * 2 ^ 64 := by
    rw [e1, Nat.shiftLeft_eq]; simp only [U128.size, U128.numBits, UScalarTy.numBits]; omega
  have v2 : i2.val = lo.val / 2 ^ 64 := by rw [e2, Nat.shiftRight_eq_div_pow]
  have v4 : i4.val = lo.val % 2 ^ 64 * 2 ^ 64 := by
    rw [e4, Nat.shiftLeft_eq]; simp only [U128.size, U128.numBits, UScalarTy.numBits]; omega
  refine spec_mono (isqrt_wide_spec _ _) fun r er => ?_
  rw [er, UScalar.val_or, Nat.or_comm, ← UScalar.val_or, or_high (k := 64) (by omega) v1, v2, v4, ← e, Int.toNat_natCast]
  refine congrArg Nat.sqrt ?_
  omega
theorem roundedUp_near (x : ℤ) (s : ℕ) (hs : 1 ≤ s) : |2 ^ s * roundedUp x s - x| ≤ 2 ^ (s - 1) := by
  have e : (2 : ℤ) ^ s = 2 * 2 ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
  have p : (0 : ℤ) < 2 ^ s := by positivity
  have h1 := Int.mul_ediv_add_emod (x + 2 ^ (s - 1)) (2 ^ s)
  have h2 := Int.emod_nonneg (x + 2 ^ (s - 1)) p.ne'
  have h3 := Int.emod_lt_of_pos (x + 2 ^ (s - 1)) p
  rw [roundedUp, abs_le]; constructor <;> linarith
theorem rounded_near (x : ℤ) (s : ℕ) (hs : 1 ≤ s) : |2 ^ s * rounded x s - x| ≤ 2 ^ (s - 1) := by
  have h := roundedUp_near |x| s hs
  rw [roundedUp] at h
  rw [rounded]
  rcases lt_trichotomy x 0 with k | k | k
  · rw [Int.sign_eq_neg_one_of_neg k, ← abs_neg]; convert h using 2; rw [abs_of_neg k]; ring
  · subst k; simp
  · rw [Int.sign_eq_one_of_pos k, one_mul]; convert h using 3; exact (abs_of_pos k).symm

end Refine.Glaze
