import Refine.GraupelFhe.Proof.Public
/-! # Wide sums: the multiple of q that centres a value -/
noncomputable section
namespace Refine.GraupelFhe
open Aeneas Aeneas.Std Aeneas.Std.WP Finset Graupel graupel_fhe

/-- The product of the first K values but number skip. -/
def but (f : ℕ → ℕ) (K skip : ℕ) : ℕ := ∏ i ∈ range K, if i = skip then 1 else f i
theorem but_all (f : ℕ → ℕ) (K : ℕ) : but f K K = ∏ i ∈ range K, f i :=
  prod_congr rfl fun i hi => if_neg (mem_range.1 hi).ne
theorem mul_but (f : ℕ → ℕ) {K i : ℕ} (hi : i < K) : f i * but f K i = ∏ j ∈ range K, f j := by
  rw [but, ← mul_prod_erase _ _ (mem_range.2 hi), ← mul_prod_erase _ f (mem_range.2 hi), if_pos rfl, one_mul]
  exact congrArg _ (prod_congr rfl fun j hj => if_neg (ne_of_mem_erase hj))
theorem but_congr {f g : ℕ → ℕ} {K skip : ℕ} (h : ∀ i < K, f i = g i) : but f K skip = but g K skip :=
  prod_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]
theorem set_at {T : Type} [Inhabited T] (l : List T) {i : ℕ} (x : T) (j : ℕ) (h : i < l.length) :
    (l.set i x)[j]! = if j = i then x else l[j]! := by
  split_ifs with c
  · subst c; simp [h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]

@[step] theorem lock_product_but_spec (primes : Slice U64) (skip : Usize) (start p : U64) (hs : start.val < p.val) :
    lock.product_but primes skip start p ⦃ r =>
      r.val = start.val * but (fun i => primes.val[i]!.val) primes.val.length skip.val % p.val ⦄ := by
  unfold lock.product_but lock.product_but_loop
  refine Rust.index_loop _ (fun k r => r.val = start.val * but (fun i => primes.val[i]!.val) k skip.val % p.val) _ _ _ _ (by simp)
    (by simp [but, Nat.mod_eq_of_lt hs]) ?_ ?_
  · intro i it it' r hi e hr
    have hi' : i.val < primes.val.length := by simpa using hi
    simp only [lock.product_but_loop.body, e, bind_tc_ok]
    show (if (i != skip) = true then _ else _ : Result _) ⦃ _ ⦄
    by_cases c : i = skip
    · subst c
      rw [if_neg (by simp), spec_ok]
      refine ⟨r, rfl, ?_⟩
      beta_reduce
      rw [hr, but, but, prod_range_succ, if_pos rfl, mul_one]
    · have c' : i.val ≠ skip.val := fun h => c (UScalar.eq_of_val_eq h)
      rw [if_pos (by simpa using c)]
      step with slice_at as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step as ⟨x, hx⟩
      refine ⟨x, rfl, ?_⟩
      rw [hx, hr, hb, ha, ← Nat.mul_mod, but, but, prod_range_succ, if_neg c', mul_assoc]
  · intro it it' r e hr
    simp only [lock.product_but_loop.body, e, bind_tc_ok]
    exact ⟨r, rfl, by simpa using hr⟩

@[step] theorem low_spec : lock.LOW ⦃ x => x.val = 2 ^ 30 - 1 ⦄ := by
  unfold lock.LOW
  step as ⟨a, ha⟩
  have : a.val = 2 ^ 30 := by rw [ha]; simp [U128.size, U128.numBits]
  step as ⟨b, hb⟩
  omega

/-- The high and the low word of a number. -/
def Split (a : Array U64 2#usize) (n : ℕ) : Prop := a.val[0]!.val = n / 2 ^ 30 ∧ a.val[1]!.val = n % 2 ^ 30
/-- Threshold i lies half-way between i q and (i + 1) q. -/
def threshold (q i : ℕ) : ℕ := (i + 1) * q - q / 2
/-- At most three numbers below 2 ^ 30. -/
def Small (f : ℕ → ℕ) (K : ℕ) : Prop := K ≤ 3 ∧ ∀ i < K, 0 < f i ∧ f i < 2 ^ 30
theorem Small.prod_le {f : ℕ → ℕ} {K : ℕ} (h : Small f K) {k : ℕ} (hk : k ≤ K) : ∏ i ∈ range k, f i ≤ 2 ^ (30 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, Nat.mul_succ, pow_add]
    exact Nat.mul_le_mul (ih (by omega)) (h.2 k hk).2.le
theorem Small.prod_lt {f : ℕ → ℕ} {K : ℕ} (h : Small f K) {k : ℕ} (hk : k ≤ K) : ∏ i ∈ range k, f i ≤ 2 ^ 90 :=
  (h.prod_le hk).trans (Nat.pow_le_pow_right (by norm_num) (by have := h.1; omega))

theorem split_make (n : U128) (hn : n.val < 2 ^ 94) (a m b : U128) (x y : U64) (ha : a.val = n.val >>> 30) (hm : m.val = 2 ^ 30 - 1)
    (hb : b.val = (n &&& m).val) (hx : x = UScalar.cast .U64 a) (hy : y = UScalar.cast .U64 b) :
    Split (Array.make 2#usize [x, y]) n.val := by
  rw [UScalar.val_and, hm, Nat.and_two_pow_sub_one_eq_mod] at hb
  rw [Nat.shiftRight_eq_div_pow] at ha
  have : x.val = a.val := by rw [hx, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  have : y.val = b.val := by rw [hy, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  constructor <;> simp [Array.make] <;> omega

theorem wide_constants_spec {K : Usize} (primes : Array U64 K) (f : ℕ → ℕ) (hf : Small f K.val)
    (hp : ∀ i < K.val, primes.val[i]!.val = f i) : lock.wide_constants primes ⦃ r => ∀ i < K.val,
      Split r.1.val[i]! ((∏ j ∈ range K.val, f j) / f i) ∧ Split r.2.val[i]! (threshold (∏ j ∈ range K.val, f j) i) ⦄ := by
  unfold lock.wide_constants lock.wide_constants_loop0 lock.wide_constants_loop1
  apply spec_bind (Pₘ := fun q : U128 => q.val = ∏ j ∈ range K.val, f j)
  · refine Rust.index_loop _ (fun k q => q.val = ∏ j ∈ range k, f j) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' q hi e hq
      simp only [lock.wide_constants_loop0.body, e, bind_tc_ok]
      step with array_at as ⟨a, ha⟩
      step as ⟨b, hb⟩
      have eb : b.val = f i := by rw [hb, ← hp i hi, ← ha]; simp
      have := hf.prod_lt (show i.val + 1 ≤ K.val from hi)
      rw [prod_range_succ, ← hq, ← eb] at this
      step as ⟨c, hc⟩
      exact ⟨c, rfl, by rw [hc, prod_range_succ, hq, eb]⟩
    · intro it it' q e hq
      simp only [lock.wide_constants_loop0.body, e, bind_tc_ok]
      exact ⟨q, rfl, hq⟩
  · intro q hq
    rw [← hq]
    have hq90 : q.val ≤ 2 ^ 90 := hq ▸ hf.prod_lt le_rfl
    refine Rust.index_loop _ (fun k r => ∀ i < k, Split r.1.val[i]! (q.val / f i) ∧ Split r.2.val[i]! (threshold q.val i))
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' ⟨o, t⟩ hi e hr
      have hK := hf.1
      simp only [lock.wide_constants_loop1.body, e, bind_tc_ok]
      step with array_at as ⟨a, ha⟩
      step as ⟨b, hb⟩
      have eb : b.val = f i := by rw [hb, ← hp i hi, ← ha]; simp
      have := (hf.2 i hi).1
      step as ⟨other, h1⟩
      have := Nat.div_le_self q.val b.val
      step as ⟨i3, h3⟩
      have e3 : i3.val = i.val := by rw [h3]; scalar_tac
      step as ⟨i4, h4⟩
      have : i4.val * q.val ≤ 3 * 2 ^ 90 := Nat.mul_le_mul (by omega) hq90
      have : q.val ≤ i4.val * q.val := Nat.le_mul_of_pos_left _ (by omega)
      step as ⟨i5, h5⟩
      step as ⟨i6, h6⟩
      step as ⟨th, h7⟩
      step as ⟨x7, g7⟩
      step as ⟨x8, g8⟩
      step as ⟨x9, g9⟩
      step as ⟨x10, g10⟩
      step as ⟨x11, g11⟩
      step as ⟨o', ho'⟩
      step as ⟨x12, g12⟩
      step as ⟨x13, g13⟩
      step as ⟨x14, g14⟩
      step as ⟨x15, g15⟩
      step as ⟨x16, g16⟩
      step as ⟨t', ht'⟩
      have s1 := split_make other (by omega) _ _ _ _ _ g7 g9 g10 g8 g11
      have s2 := split_make th (by omega) _ _ _ _ _ g12 g14 g15 g13 g16
      refine ⟨(o', t'), rfl, fun j hj => ?_⟩
      simp only [ho', ht', Array.set_val_eq]
      rw [set_at _ _ _ (by simpa using hi), set_at _ _ _ (by simpa using hi)]
      split_ifs with c
      · subst c
        rw [h1, eb] at s1
        rw [h7, h5, h6, h4, e3] at s2
        exact ⟨s1, s2⟩
      · exact hr j (by omega)
    · rintro it it' ⟨o, t⟩ e hr
      simp only [lock.wide_constants_loop1.body, e, bind_tc_ok]
      exact ⟨_, rfl, hr⟩

theorem multiple_spec {K : Usize} (y : Slice U32) (j : Usize) (others thresholds : Array (Array U64 2#usize) K) (f : ℕ → ℕ)
    (hf : Small f K.val) (hj : j.val < 15360) (hl : K.val * 15360 ≤ y.val.length)
    (hy : ∀ i < K.val, y.val[15360 * i + j.val]!.val < f i)
    (hc : ∀ i < K.val, Split others.val[i]! ((∏ j ∈ range K.val, f j) / f i) ∧
      Split thresholds.val[i]! (threshold (∏ j ∈ range K.val, f j) i)) :
    lock.multiple y j others thresholds ⦃ v => v.val = ∑ i ∈ range K.val, if threshold (∏ j ∈ range K.val, f j) i ≤
      ∑ i ∈ range K.val, y.val[15360 * i + j.val]!.val * ((∏ j ∈ range K.val, f j) / f i) then 1 else 0 ⦄ := by
  have hK := hf.1
  have hq90 := hf.prod_lt le_rfl
  generalize ∏ j ∈ range K.val, f j = q at *
  unfold lock.multiple lock.multiple_loop0 lock.multiple_loop1
  let I (k : ℕ) (x : U64 × U64) : Prop := x.1.val * 2 ^ 30 + x.2.val = ∑ i ∈ range k, y.val[15360 * i + j.val]!.val * (q / f i) ∧
    x.1.val ≤ k * 2 ^ 60 ∧ x.2.val ≤ k * 2 ^ 60
  apply spec_bind (Pₘ := I K.val)
  · refine Rust.index_loop _ I _ _ _ _ (by simp) (by simp [I]) ?_ ?_
    · rintro i it it' ⟨high, low⟩ hi e ⟨h1, h2, h3⟩
      simp only at h1 h2 h3
      simp only [lock.multiple_loop0.body, e, bind_tc_ok, degree_eq]
      have : (i.val + 1) * 15360 ≤ K.val * 15360 := Nat.mul_le_mul_right _ hi
      step as ⟨i2, e2⟩
      step as ⟨i3, e3⟩
      step with slice_at as ⟨w, ew⟩
      step as ⟨y1, ey⟩
      have e1 : y1.val = y.val[15360 * i.val + j.val]!.val := by rw [ey, ew, e3, e2, Nat.mul_comm]; simp
      have b1 := hy i hi
      have b2 := (hf.2 i hi).2
      rw [← e1] at b1
      step with array_at as ⟨a, ea⟩
      step with array_at as ⟨hi5, e5⟩
      obtain ⟨⟨s1, s2⟩, -⟩ := hc i hi
      rw [← ea] at s1 s2
      rw [← e5] at s1
      have m1 : y1.val * (q / f i) ≤ q := (Nat.mul_le_mul_right _ b1.le).trans (Nat.mul_div_le _ _)
      have m2 : y1.val * hi5.val ≤ 2 ^ 60 := by
        rw [s1]
        have : y1.val * (q / f i / 2 ^ 30) * 2 ^ 30 ≤ y1.val * (q / f i) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
        omega
      step as ⟨i6, e6⟩
      step as ⟨high1, e7⟩
      step with array_at as ⟨a1, ea1⟩
      step with array_at as ⟨lo7, e8⟩
      have e8' : lo7.val = q / f i % 2 ^ 30 := by rw [e8, ea1, ← ea, s2]
      have m3 : y1.val * lo7.val ≤ 2 ^ 30 * 2 ^ 30 := Nat.mul_le_mul (by omega) (by omega)
      step as ⟨i8, e9⟩
      step as ⟨low1, e10⟩
      refine ⟨(high1, low1), rfl, ?_, by simp only; omega, by simp only; omega⟩
      simp only
      rw [sum_range_succ, ← h1, ← e1, e7, e10, e6, e9, s1, e8']
      conv_rhs => rw [← Nat.div_add_mod (q / f i) (2 ^ 30)]
      ring
    · rintro it it' ⟨high, low⟩ e h
      simp only [lock.multiple_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, h⟩
  · rintro ⟨high, low⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3 ⊢
    rw [← h1]
    step as ⟨a, ha⟩
    rw [Nat.shiftRight_eq_div_pow] at ha
    step as ⟨high1, e1⟩
    step as ⟨m, em⟩
    step as ⟨m', em'⟩
    have : m'.val = 2 ^ 30 - 1 := by rw [em', UScalar.cast_val_eq, em]; simp
    step as ⟨low1, e2⟩
    rw [UScalar.val_and, this, Nat.and_two_pow_sub_one_eq_mod] at e2
    refine Rust.index_loop _ (fun k v => v.val = ∑ i ∈ range k, (if threshold q i ≤ high.val * 2 ^ 30 + low.val then 1 else 0) ∧ v.val ≤ k)
      _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' v hi e ⟨hv, hv'⟩
      simp only [lock.multiple_loop1.body, e, bind_tc_ok]
      obtain ⟨-, s1, s2⟩ := hc i hi
      have ht : threshold q i.val ≤ 3 * 2 ^ 90 := (Nat.sub_le _ _).trans (Nat.mul_le_mul (by omega) hq90)
      step with array_at as ⟨a0, ea0⟩
      step with array_at as ⟨t0, et0⟩
      step with array_at as ⟨a1, ea1⟩
      step with array_at as ⟨t1, et1⟩
      have v0 : t0.val = threshold q i.val / 2 ^ 30 := by rw [et0, ea0]; exact s1
      have v1 : t1.val = threshold q i.val % 2 ^ 30 := by rw [et1, ea1]; exact s2
      step as ⟨i3, e3⟩
      have b3 : i3.val = if low1.val < t1.val then 1 else 0 := by rw [e3]; split_ifs with c <;> simp [c]
      have : i3.val ≤ 1 := by split_ifs at b3 <;> omega
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      have b5 : i5.val = if i4.val ≤ high1.val then 1 else 0 := by rw [e5]; split_ifs with c <;> simp [c]
      have : i5.val ≤ 1 := by split_ifs at b5 <;> omega
      step as ⟨v', e6⟩
      refine ⟨v', rfl, ?_, by omega⟩
      rw [sum_range_succ, ← hv, e6, b5]
      split_ifs at b3 ⊢ <;> omega
    · rintro it it' v e hv
      simp only [lock.multiple_loop1.body, e, bind_tc_ok]
      exact ⟨v, rfl, hv.1⟩

end Refine.GraupelFhe
