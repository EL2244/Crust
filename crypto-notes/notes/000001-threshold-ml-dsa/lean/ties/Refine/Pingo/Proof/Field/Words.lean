import Refine.Pingo.Proof.Base
/-! # Four words as one number: carries, borrows and the two reductions -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Rust.Scalar ControlFlow field
namespace Fd

/-- The number in the first k words. -/
def low (l : List U64) (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, (l[i]!).val * 2 ^ (64 * i)
@[simp] theorem low_zero (l) : low l 0 = 0 := rfl
theorem low_succ (l k) : low l (k + 1) = low l k + (l[k]!).val * 2 ^ (64 * k) := Finset.sum_range_succ _ _
theorem low_congr {l m : List U64} {k} (h : ∀ i < k, l[i]! = m[i]!) : low l k = low m k :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]
theorem set_ne (l : List U64) {i j : ℕ} (v) (h : j ≠ i) : (l.set i v)[j]! = l[j]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne h.symm]
theorem set_eq (l : List U64) {i : ℕ} (v) (h : i < l.length) : (l.set i v)[i]! = v := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]
theorem low_set (l : List U64) {i k : ℕ} (v) (h : k ≤ i) : low (l.set i v) k = low l k :=
  low_congr fun j hj => set_ne l v (by omega)
theorem low_set_succ (l : List U64) {i : ℕ} (v) (h : i < l.length) : low (l.set i v) (i + 1) = low l i + v.val * 2 ^ (64 * i) := by
  rw [low_succ, low_set l v le_rfl, set_eq l v h]
theorem lt64 (x : U64) : x.val < 2 ^ 64 := x.hBounds
theorem pow_next (k : ℕ) : 2 ^ (64 * (k + 1)) = 2 ^ 64 * 2 ^ (64 * k) := by rw [← pow_add]; congr 1; ring
theorem low_lt (l k) : low l k < 2 ^ (64 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [low_succ, pow_next]
    have := Nat.mul_le_mul_right (2 ^ (64 * k)) (show (l[k]!).val + 1 ≤ 2 ^ 64 from lt64 _)
    nlinarith
theorem low_cons (a : U64) (l k) : low (a :: l) (k + 1) = a.val + 2 ^ 64 * low l k := by
  induction k with
  | zero => simp [low_succ]
  | succ k ih =>
    rw [low_succ, ih, low_succ, pow_next, List.getElem!_cons_succ]
    generalize 2 ^ 64 = B; ring
theorem digits_eq (l : List U64) : Nat.ofDigits (2 ^ 64) (nats l) = low l l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.length_cons, low_cons, ← ih]; simp [nats, Nat.ofDigits_cons]
theorem whole_eq (x : Fe) : whole x = low x.val 4 := by rw [whole, digits_eq]; simp
theorem low_four (l) : low l 4 = (l[0]!).val + (l[1]!).val * 2 ^ 64 + (l[2]!).val * 2 ^ 128 + (l[3]!).val * 2 ^ 192 := by
  simp [low, Finset.sum_range_succ]
theorem whole_lt (x : Fe) : whole x < 2 ^ 256 := by rw [whole_eq]; exact low_lt _ 4
theorem low_zeros (N : Usize) (k) : low (Array.repeat N 0#u64).val k = 0 :=
  Finset.sum_eq_zero fun i _ => by
    by_cases h : i < N.val <;> simp [h]
theorem bang {N : Usize} (a : Std.Array U64 N) (i : ℕ) (h : i < a.val.length) : a.val[i] = a.val[i]! := (getElem!_pos a.val i h).symm
theorem whole_inj {x y : Fe} (h : whole x = whole y) : x = y := by
  rw [whole_eq, whole_eq, low_four, low_four] at h
  have a0 := lt64 x.val[0]!; have a1 := lt64 x.val[1]!; have a2 := lt64 x.val[2]!; have a3 := lt64 x.val[3]!
  have b0 := lt64 y.val[0]!; have b1 := lt64 y.val[1]!; have b2 := lt64 y.val[2]!; have b3 := lt64 y.val[3]!
  refine Aeneas.Std.Array.ext _ _ (List.ext_getElem (by simp) fun i hi hj => ?_)
  rw [bang, bang, UScalar.eq_equiv]
  have : i < 4 := by simpa using hi
  interval_cases i <;> omega

theorem c64 (x : U128) : (UScalar.cast .U64 x).val = x.val % 2 ^ 64 := by rw [UScalar.cast_val_eq]; rfl
theorem c128 (x : U64) : (UScalar.cast .U128 x).val = x.val := by simp
theorem max128 : U128.max = 2 ^ 128 - 1 := by simp [U128.max, U128.numBits]
theorem max64 : core.num.U64.MAX.val = 2 ^ 64 - 1 := by simp [core.num.U64.MAX]; rfl
theorem rmax : U64.rMax = 2 ^ 64 - 1 := rfl

@[step] theorem adc_spec (a b c : U64) : adc a b c ⦃ s d => s.val + 2 ^ 64 * d.val = a.val + b.val + c.val ⦄ := by
  unfold adc
  have := lt64 a; have := lt64 b; have := lt64 c; have := max128
  simp only [lift, bind_tc_ok]
  step as ⟨x, hx⟩
  step as ⟨t, ht⟩
  step as ⟨u, hu⟩
  simp only [c128] at hx ht
  rw [Nat.shiftRight_eq_div_pow] at hu
  simp only [c64]
  omega
@[step] theorem sbb_spec (a b c : U64) : sbb a b c ⦃ s d => d.val ≤ 1 ∧ (c.val ≤ 1 → s.val + b.val + c.val = a.val + 2 ^ 64 * d.val) ⦄ := by
  unfold sbb
  have := lt64 a; have := lt64 b; have := lt64 c; have := max128
  simp only [lift, bind_tc_ok]
  step as ⟨x, hx⟩
  step as ⟨u, hu⟩
  rw [core.num.U128.wrapping_sub_val_eq, size_eq, hx, Nat.shiftRight_eq_div_pow] at hu
  simp only [c128] at hu
  simp only [c64, core.num.U128.wrapping_sub_val_eq, size_eq, hx, c128]
  change _ = (_ + (2 ^ 128 - _)) % 2 ^ 128 / _ at hu
  change _ ∧ (_ → (_ + (2 ^ 128 - _)) % 2 ^ 128 % _ + _ + _ = _)
  omega
theorem half_spec : (core.num.U64.MAX >>> 1#i32 : Result U64) ⦃ r => r.val = 2 ^ 63 - 1 ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, rmax]; rfl
@[step] theorem P_spec : P ⦃ p => low p.val 4 = prime ⦄ := by
  unfold P
  have := max64
  step as ⟨a, ha⟩
  step with half_spec as ⟨b, hb⟩
  rw [low_four]
  simp [ha, hb, rmax, prime]
theorem neg_mask (b : U64) (h : b.val ≤ 1) : core.num.U64.wrapping_neg b ⦃ m => Mask m (b.val = 1) ⦄ := by
  step as ⟨m, hm⟩
  refine Mask.of_val ?_
  rw [hm]
  rcases (by omega : b.val = 0 ∨ b.val = 1) with e | e <;> simp [e]

theorem carry_step {s d a b c P L X Y : ℕ} (h : s + 2 ^ 64 * d = a + b + c) (i : L + P * c = X + Y) :
    L + s * P + 2 ^ 64 * P * d = X + a * P + (Y + b * P) := by
  zify at *; linear_combination i + P * h
theorem borrow_step {s d a b c P L X Y : ℕ} (h : s + b + c = a + 2 ^ 64 * d) (i : L + Y = X + P * c) :
    L + s * P + (Y + b * P) = X + a * P + 2 ^ 64 * P * d := by
  zify at *; linear_combination i + P * h

theorem once_spec (x : Std.Array U64 4#usize) (h : low x.val 4 < 2 * prime) : once x ⦃ r => low r.val 4 = low x.val 4 % prime ⦄ := by
  unfold once
  obtain ⟨p, ep, hp⟩ := spec_imp_exists P_spec
  refine spec_bind (Pₘ := fun r => r.2.val ≤ 1 ∧ low r.1.val 4 + low p.val 4 = low x.val 4 + 2 ^ (64 * 4) * r.2.val) ?_ ?_
  · unfold once_loop0
    refine index_loop _ (fun k s => s.2.val ≤ 1 ∧ low s.1.val k + low p.val k = low x.val k + 2 ^ (64 * k) * s.2.val) _ _ _ _
      (by simp) (by simp) ?_ ?_
    · rintro i it it' ⟨l, b⟩ hi e ⟨h1, h2⟩
      have hi : i.val < 4 := by simpa using hi
      simp only [once_loop0.body, e, ep, bind_tc_ok]
      step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      step as ⟨s, d, h3, h4⟩
      step as ⟨l', hl⟩
      refine ⟨_, rfl, h3, ?_⟩
      rw [bang] at hu hv
      rw [hl, Array.set_val_eq, low_set_succ _ _ (by simpa using hi), low_succ, low_succ, pow_next, ← hu, ← hv]
      exact borrow_step (h4 h1) h2
    · rintro it it' ⟨l, b⟩ e h
      simpa [once_loop0.body, e] using h
  · rintro ⟨l, b⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    step with neg_mask b h1 as ⟨m, hm⟩
    step as ⟨k, hk⟩
    subst hk
    unfold once_loop1
    refine spec_mono (fill_loop _ (fun j v => v = if b.val = 1 then x.val[j]! else l.val[j]!) _ _ _ (by simp) (by simp) ?_ ?_) ?_
    · intro i it it' o _ hi e _ _
      have hi : i.val < 4 := by simpa using hi
      simp only [once_loop1.body, e, lift, bind_tc_ok]
      step as ⟨u, hu⟩
      step as ⟨u', hu'⟩
      step as ⟨v, hv⟩
      step as ⟨o', ho⟩
      rw [bang] at hu hu' hv
      rw [ho, ← hu, ← hv, hu', ← hu, ← hm.swap_left]
      congr 3
      exact ueq (congrArg (u.bv ^^^ ·) (BitVec.and_comm _ _))
    · intro it it' o e
      simp [once_loop1.body, e]
    · rintro r ⟨h3, -⟩
      have lt := low_lt l.val 4
      rw [hp] at h2
      unfold prime at *
      by_cases c : b.val = 1
      · rw [low_congr (m := x.val) fun j hj => by rw [h3 j (by simp) (by simpa using hj), if_pos c]]
        omega
      · rw [low_congr (m := l.val) fun j hj => by rw [h3 j (by simp) (by simpa using hj), if_neg c]]
        omega

theorem raised_spec (x : Std.Array U64 4#usize) (b : U64) (h : b.val ≤ 1) :
    raised x b ⦃ r => low r.val 4 = (low x.val 4 + b.val * prime) % 2 ^ 256 ⦄ := by
  unfold raised
  obtain ⟨p, ep, hp⟩ := spec_imp_exists P_spec
  step with neg_mask b h as ⟨m, hm⟩
  step as ⟨k, hk⟩
  subst hk
  unfold raised_loop
  refine index_loop _ (fun k s => (∀ j, k ≤ j → s.1.val[j]! = x.val[j]!) ∧
    low s.1.val k + 2 ^ (64 * k) * s.2.val = low x.val k + b.val * low p.val k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨l, c⟩ hi e ⟨h1, h2⟩
    have hi : i.val < 4 := by simpa using hi
    simp only [raised_loop.body, e, ep, lift, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨s, d, h4⟩
    step as ⟨l', hl⟩
    rw [bang] at hu hv
    rw [h1 _ le_rfl] at hu
    refine ⟨_, rfl, fun j hj => by rw [hl, Array.set_val_eq, set_ne _ _ (by omega), h1 j (by omega)], ?_⟩
    have e3 : (v &&& k).val = b.val * v.val := by rw [hm.and_right]; rcases (by omega : b.val = 0 ∨ b.val = 1) with c | c <;> simp [c]
    rw [hl, Array.set_val_eq, low_set_succ _ _ (by simpa using hi), low_succ, low_succ, pow_next, ← hu, ← hv, mul_add, ← mul_assoc, ← e3]
    exact carry_step h4 h2
  · rintro it it' ⟨l, c⟩ e ⟨-, h2⟩
    simp only [raised_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    have := low_lt l.val 4
    change low l.val 4 + 2 ^ (64 * 4) * c.val = low x.val 4 + b.val * low p.val 4 at h2
    rw [← hp, ← h2]; omega

/-- The words with the top bit cleared. -/
theorem low_clear (x : Std.Array U64 4#usize) (u m : U64) (hu : u = x.val[3]!) (hm : m.val = 2 ^ 63 - 1) :
    low (x.set 3#usize (u &&& m)).val 4 = low x.val 4 % 2 ^ 255 := by
  have := low_lt x.val 3
  rw [Array.set_val_eq, show (3#usize).val = 3 by simp, low_set_succ _ _ (by simp), low_succ x.val 3, and_low hm, ← hu]
  omega

theorem fold_spec (x : Std.Array U64 4#usize) (top : U64) (h : top.val < 2 ^ 50) :
    fold x top ⦃ r => low r.val 4 = (low x.val 4 + 2 ^ 256 * top.val) % prime ⦄ := by
  unfold fold
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨u, hu⟩
  step as ⟨t, ht⟩
  step as ⟨k, hk⟩
  step with half_spec as ⟨m, hm⟩
  step as ⟨u', hu'⟩
  step as ⟨y, hy⟩
  have hu : u = x.val[3]! := hu.trans (bang ..)
  have hu' : u' = x.val[3]! := hu'.trans (bang ..)
  have ul := lt64 u
  rw [Nat.shiftRight_eq_div_pow] at ht
  have va : a.val = top.val * 2 ^ 1 := by rw [ha, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)
  have vk : k.val = t.val + top.val * 2 ^ 1 := by
    rw [hk, ← or_high (x := t) (by omega) va, UScalar.val_or, UScalar.val_or, Nat.or_comm]
  generalize hc : core.num.U64.wrapping_mul k 19#u64 = c
  have vc : c.val = k.val * 19 := by
    rw [← hc, core.num.U64.wrapping_mul_val_eq, size_eq]; exact Nat.mod_eq_of_lt (by show k.val * 19 < 2 ^ 64; omega)
  have vy := low_clear x u' m hu' hm
  rw [← hy] at vy
  refine spec_bind (Pₘ := fun r => low r.val 4 = low y.val 4 + c.val) ?_ fun z hz => ?_
  · unfold field.fold_loop
    refine index_loop _ (fun k s => (∀ j, k ≤ j → s.1.val[j]! = y.val[j]!) ∧
      low s.1.val k + 2 ^ (64 * k) * s.2.val = low y.val k + c.val) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' ⟨l, c⟩ hi e ⟨h1, h2⟩
      have hi : i.val < 4 := by simpa using hi
      simp only [fold_loop.body, e, bind_tc_ok]
      step as ⟨v, hv⟩
      step as ⟨s, d, h4⟩
      step as ⟨l', hl⟩
      rw [bang, h1 _ le_rfl] at hv
      refine ⟨_, rfl, fun j hj => by rw [hl, Array.set_val_eq, set_ne _ _ (by omega), h1 j (by omega)], ?_⟩
      rw [hl, Array.set_val_eq, low_set_succ _ _ (by simpa using hi), low_succ, pow_next, ← hv]
      simpa using carry_step (b := 0) (by simpa using h4) h2
    · rintro it it' ⟨l, c⟩ e ⟨-, h2⟩
      simp only [fold_loop.body, e, bind_tc_ok]
      refine ⟨_, rfl, ?_⟩
      change low l.val 4 + 2 ^ (64 * 4) * c.val = low y.val 4 + _ at h2
      omega
  · have := low_lt x.val 3
    have e4 : low x.val 4 = _ := low_succ x.val 3
    rw [← hu] at e4
    refine spec_mono (once_spec z (by unfold prime; omega)) fun r hr => ?_
    rw [hr, hz]
    have : low x.val 4 + 2 ^ 256 * top.val = low y.val 4 + c.val + prime * k.val := by unfold prime; omega
    rw [this, Nat.add_mul_mod_self_left]
end Fd

end Refine.Pingo
