import Ml87.Glaze.Moulin.Proof.Engine.FactsStrandRing
import Ml87.Glaze.Moulin.Proof.Engine.Old
-- A copy of `Moulin.Proof.Engine.FactsStrand`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine
open Classical Finset
variable {d e j k : ℕ} {x y u : O}

theorem sum_co_strand {M : Type} [AddCommMonoid M] (hd : d ∣ 16384) (f : ℤ → M) (hf : f 0 = 0) (j : ℕ) (x : O) :
    ∑ i ∈ range 16384, f (co (strand d j x) i) = ∑ m ∈ range (16384 / d), f (co x (d * m + j)) := by
  have h0 := pos_of_dvd16384 hd
  rw [← sum_range_div_mod hd, sum_eq_single 0]
  · refine sum_congr rfl fun m hm => ?_
    have : d * m < 16384 := lt_of_lt_of_le ((Nat.mul_lt_mul_left h0).2 (mem_range.1 hm)) (Nat.mul_div_le _ _)
    rw [add_zero, co_strand hd, if_pos ⟨dvd_mul_right d m, this⟩]
  · refine fun i hi hi0 => sum_eq_zero fun m _ => ?_
    rw [co_strand hd, if_neg, hf]
    exact fun h => hi0 (Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_iff_right (dvd_mul_right d m)).2 h.1) (mem_range.1 hi))
  · exact fun h => absurd (mem_range.2 h0) h
theorem sum_co_strand_le (hd : d ∣ 16384) (f : ℤ → ℤ) (hf : f 0 = 0) (hf' : ∀ a, 0 ≤ f a) (j : ℕ) (x : O) :
    ∑ i ∈ range 16384, f (co (strand d j x) i) ≤ ∑ i ∈ range 16384, f (co x i) := by
  have h0 := pos_of_dvd16384 hd
  rw [sum_co_strand hd f hf, ← sum_image (g := fun m => d * m + j) (f := fun i => f (co x i))
    fun a _ b _ h => Nat.eq_of_mul_eq_mul_left h0 (Nat.add_right_cancel h)]
  rw [← sum_filter_of_ne (p := (· < 16384)) fun i _ hi => not_le.1 fun h => hi (by rw [co_eq_zero x h, hf])]
  exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.2 (mem_filter.1 hi).2) fun _ _ _ => hf' _
theorem size_strand_le (hd : d ∣ 16384) (j : ℕ) (x : O) : size (strand d j x) ≤ size x :=
  size_le_iff.2 fun i => by
    rw [co_strand hd]
    split_ifs
    · exact natAbs_le_size x _
    · exact Nat.zero_le _
theorem lenSq_strand_le (hd : d ∣ 16384) (j : ℕ) (x : O) : lenSq (strand d j x) ≤ lenSq x :=
  sum_co_strand_le hd (· ^ 2) rfl (fun _ => sq_nonneg _) j x
theorem sum_lenSq_strand (hd : d ∣ 16384) (x : O) : ∑ j ∈ range d, lenSq (strand d j x) = lenSq x :=
  (sum_congr rfl fun j _ => sum_co_strand hd (· ^ 2) rfl j x).trans (sum_range_div_mod hd fun i => co x i ^ 2)
theorem lenSq_strand4 (x : O) : ∑ j ∈ range 1, lenSq (strand 1 j x) = lenSq x := sum_lenSq_strand (by norm_num) x
theorem In.lenSq_le (hd : d ∣ 16384) (hx : In d x) : lenSq x ≤ (16384 / d : ℕ) * (size x : ℤ) ^ 2 := by
  have h := sum_le_card_nsmul (range (16384 / d)) (fun m => co x (d * m + 0) ^ 2) ((size x : ℤ) ^ 2) fun i _ => by
    rw [← Int.natAbs_sq]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast natAbs_le_size x _) 2
  rw [card_range, nsmul_eq_mul, ← sum_co_strand hd (· ^ 2) rfl 0 x, show strand d 0 x = x from hx] at h
  exact h

private theorem four : 1 ∣ 16384 := by norm_num
private theorem h128 : 128 ∣ 16384 := by norm_num
theorem strand_one (x : O) : strand 1 0 x = x := by
  have h := sum_strand (d := 1) four x
  rwa [sum_range_one, pow_zero, one_mul] at h
theorem In_one_all (x : O) : In 1 x := strand_one x
theorem strand_dot (hj : j < 1) (x y : O) : strand 1 j (dot x y) = strand 1 j x * strand 1 j y := by
  obtain rfl : j = 0 := by omega
  rw [strand_one, strand_one, strand_one]
theorem dot_add (x y z : O) : dot x (y + z) = dot x y + dot x z := mul_add _ _ _
theorem add_dot (x y z : O) : dot (x + y) z = dot x z + dot y z := add_mul _ _ _
theorem dot_smul (a : ℤ) (x y : O) : dot (a • x) y = a • dot x y := smul_mul_assoc _ _ _
theorem co_mul_sq_le (x y : O) (n : ℕ) : co (x * y) n ^ 2 ≤ lenSq x * lenSq y := by
  rw [← Int.natAbs_sq]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast natAbs_le_size _ n) 2).trans (size_mul_sq_le x y)
theorem low_add (x y : O) (g : Fin 42) : low (x + y) g = low x g + low y g := strand_add 128 g x y
theorem low_mul (hu : In 128 u) (x : O) (g : Fin 42) : low (u * x) g = u * low x g :=
  strand_mul h128 (g.2.trans (by norm_num)) hu x
theorem In_low (x : O) (g : Fin 42) : In 128 (low x g) := In_strand h128 g x
theorem fold_add (x y : O) : fold (x + y) = fold x + fold y := strand_add 128 0 x y
theorem fold_mul (hu : In 128 u) (x : O) : fold (u * x) = u * fold x := strand_mul h128 (by norm_num) hu x
theorem In_fold (x : O) : In 128 (fold x) := In_strand h128 0 x
theorem co_fold_zero (x : O) : co (fold x) 0 = co x 0 := by
  rw [fold, co_strand h128, if_pos ⟨dvd_zero _, by norm_num⟩]
theorem const_dot_sq_le_lenSq (x y : O) : co (fold (dot x y)) 0 ^ 2 ≤ lenSq x * lenSq y := by
  rw [co_fold_zero]; exact co_mul_sq_le _ _ _
end Moulin.Engine
