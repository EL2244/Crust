import Moulin.Proof.Engine.FactsDeg
noncomputable section
namespace Moulin.Engine
open Classical Finset
variable {ι : Type} {k : ℕ} {x y : O}

theorem co_eq_zero (x : O) {i : ℕ} (h : 16384 ≤ i) : co x i = 0 := Facts.c_eq_zero x h
theorem ext_co (h : ∀ i < 16384, co x i = co y i) : x = y := Facts.ext h
theorem co_zero (i : ℕ) : co 0 i = 0 := Facts.c_zero i
theorem co_add (x y : O) (i : ℕ) : co (x + y) i = co x i + co y i := Facts.c_add x y i
theorem co_neg (x : O) (i : ℕ) : co (-x) i = -co x i := Facts.c_neg x i
theorem co_sub (x y : O) (i : ℕ) : co (x - y) i = co x i - co y i := Facts.c_sub x y i
theorem co_smul (a : ℤ) (x : O) (i : ℕ) : co (a • x) i = a * co x i := Facts.c_smul a x i
theorem co_sum (s : Finset ι) (f : ι → O) (i : ℕ) : co (∑ k ∈ s, f k) i = ∑ k ∈ s, co (f k) i := Facts.c_sum s f i
theorem co_intCast (a : ℤ) (i : ℕ) : co (a : O) i = if i = 0 then a else 0 := Facts.c_intCast a i
theorem co_one (i : ℕ) : co 1 i = if i = 0 then 1 else 0 := Facts.c_one i
theorem Z_pow_16384 : Z ^ 16384 = -1 := Facts.rt_pow_n
theorem Z_pow_32768 : Z ^ 32768 = 1 := by
  rw [show (32768 : ℕ) = 16384 * 2 from rfl, pow_mul, Z_pow_16384, neg_one_sq]
theorem co_Z_pow (h : k < 16384) (i : ℕ) : co (Z ^ k) i = if i = k then 1 else 0 := Facts.c_rt_pow h i
theorem co_Z_pow_mul (hk : k ≤ 16384) (x : O) {i : ℕ} (hi : i < 16384) :
    co (Z ^ k * x) i = if k ≤ i then co x (i - k) else -co x (i + 16384 - k) := Facts.c_rt_pow_mul hk x hi
theorem co_poly (d : ℕ) (v : ℕ → ℤ) (i : ℕ) :
    co (poly d v) i = if d ∣ i ∧ i / d < 16384 / d then v (i / d) else 0 := by
  have hterm : ∀ m ∈ range (16384 / d), co (v m • Z ^ (d * m)) i = if i = d * m then v m else 0 := by
    intro m hm
    have hm := mem_range.1 hm
    have hd : 0 < d := Nat.pos_of_ne_zero fun h => by subst h; simp at hm
    have hlt : d * m < 16384 := lt_of_lt_of_le ((Nat.mul_lt_mul_left hd).2 hm) (Nat.mul_div_le _ _)
    rw [co_smul, co_Z_pow hlt]
    split_ifs <;> simp
  rw [poly, co_sum, sum_congr rfl hterm]
  split_ifs with hi
  · obtain ⟨⟨m, rfl⟩, hm⟩ := hi
    have hd : 0 < d := Nat.pos_of_ne_zero fun h => by subst h; simp at hm
    rw [Nat.mul_div_cancel_left _ hd] at hm ⊢
    rw [sum_eq_single m (fun b _ hb => if_neg fun e => hb (Nat.eq_of_mul_eq_mul_left hd e).symm)
      (fun h => absurd (mem_range.2 hm) h), if_pos rfl]
  · refine sum_eq_zero fun m hm => if_neg fun e => hi ⟨⟨m, e⟩, ?_⟩
    have hm := mem_range.1 hm
    have hd : 0 < d := Nat.pos_of_ne_zero fun h => by subst h; simp at hm
    rwa [e, Nat.mul_div_cancel_left _ hd]
theorem co_onCo (f : ℤ → ℤ) (x : O) (i : ℕ) : co (onCo f x) i = if i < 16384 then f (co x i) else 0 := by
  rw [onCo, co_poly]; simp
theorem poly_add (d : ℕ) (v w : ℕ → ℤ) : poly d (v + w) = poly d v + poly d w := by
  simp only [poly, Pi.add_apply, add_smul, sum_add_distrib]
theorem poly_smul (d : ℕ) (a : ℤ) (v : ℕ → ℤ) : poly d (a • v) = a • poly d v := by
  simp only [poly, Pi.smul_apply, smul_eq_mul, mul_smul, smul_sum]
theorem poly_congr (d : ℕ) {v w : ℕ → ℤ} (h : ∀ i < 16384 / d, v i = w i) : poly d v = poly d w :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]

theorem len2_eq [Fintype ι] (v : ι → O) : len2 v = ∑ s, lenSq (v s) := rfl
theorem size_le_iff {b : ℕ} : size x ≤ b ↔ ∀ i, (co x i).natAbs ≤ b := Facts.sizeN_le_iff
theorem natAbs_le_size (x : O) (i : ℕ) : (co x i).natAbs ≤ size x := Facts.natAbs_le_sizeN x i
theorem exists_size (x : O) : ∃ i < 16384, size x = (co x i).natAbs := by
  obtain ⟨i, hi, h⟩ := exists_mem_eq_sup (range 16384) ⟨0, mem_range.2 (by norm_num)⟩ fun i => (co x i).natAbs
  exact ⟨i, mem_range.1 hi, h⟩
theorem size_eq_zero : size x = 0 ↔ x = 0 := by
  constructor
  · intro h
    exact ext_co fun i _ => by
      have := natAbs_le_size x i
      rw [h, Nat.le_zero, Int.natAbs_eq_zero] at this
      rw [this, co_zero]
  · rintro rfl
    exact Nat.le_zero.1 (size_le_iff.2 fun i => by simp [co_zero])
theorem size_add_le (x y : O) : size (x + y) ≤ size x + size y := Facts.sizeN_add_le x y
theorem size_neg (x : O) : size (-x) = size x := Facts.sizeN_neg x
theorem size_sub_le (x y : O) : size (x - y) ≤ size x + size y := Facts.sizeN_sub_le x y
theorem size_smul (a : ℤ) (x : O) : size (a • x) = a.natAbs * size x := by
  apply le_antisymm
  · exact size_le_iff.2 fun i => by
      rw [co_smul, Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (natAbs_le_size x i)
  · obtain ⟨i, -, h⟩ := exists_size x
    rw [h, ← Int.natAbs_mul, ← co_smul]; exact natAbs_le_size _ i
theorem size_sum_le (s : Finset ι) (f : ι → O) : size (∑ i ∈ s, f i) ≤ ∑ i ∈ s, size (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [size_eq_zero]
  | cons a s ha ih => rw [sum_cons, sum_cons]; exact (size_add_le _ _).trans (Nat.add_le_add_left ih _)
theorem len1_le (x : O) : len1 x ≤ 16384 * size x := by
  have := sum_le_card_nsmul (range 16384) (fun i => (co x i).natAbs) (size x) fun i _ => natAbs_le_size x i
  simpa [len1] using this
theorem lenSq_nonneg (x : O) : 0 ≤ lenSq x := Facts.lenSqN_nonneg x
theorem lenSq_neg (x : O) : lenSq (-x) = lenSq x := by simp only [lenSq, co_neg, neg_sq]
theorem size_sq_le (x : O) : (size x : ℤ) ^ 2 ≤ lenSq x := by
  obtain ⟨i, hi, h⟩ := exists_size x
  rw [h, Int.natAbs_sq]
  exact single_le_sum (f := fun i => co x i ^ 2) (fun j _ => sq_nonneg _) (mem_range.2 hi)
theorem lenSq_le (x : O) : lenSq x ≤ 16384 * (size x : ℤ) ^ 2 := by
  have := sum_le_card_nsmul (range 16384) (fun i => co x i ^ 2) ((size x : ℤ) ^ 2) fun i _ => by
    rw [← Int.natAbs_sq]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast natAbs_le_size x i) 2
  simpa only [lenSq, card_range, nsmul_eq_mul, Nat.cast_ofNat] using this
theorem size_mul_le (x y : O) : size (x * y) ≤ len1 x * size y := Facts.sizeN_mul_le x y
theorem size_mul_sq_le (x y : O) : (size (x * y) : ℤ) ^ 2 ≤ lenSq x * lenSq y := Facts.sizeN_mul_sq_le x y
end Moulin.Engine
