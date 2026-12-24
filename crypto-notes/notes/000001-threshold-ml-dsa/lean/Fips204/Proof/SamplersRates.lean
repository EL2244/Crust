import Fips204.Proof.SamplersCount
/-! # The rates at which the samplers of FIPS 204 run out, by exact counts -/
namespace Fips204.Count
open Common
open Finset
/-- With one rate of rejection at all turns, the count is a binomial tail. -/
theorem misses_const (a r m k j : ℕ) : misses a (fun _ => r) m k j = ∑ i ∈ range j, m.choose i * (a - r) ^ i * r ^ (m - i) := by
  induction m generalizing k j with
  | zero => cases j <;> simp [misses, sum_range_succ']
  | succ m ih =>
    cases j with
    | zero => simp [misses]
    | succ j =>
      rw [misses, ih, ih, sum_range_succ', sum_range_succ', mul_add, mul_sum, mul_sum, ← add_assoc, ← sum_add_distrib]
      congr 1
      · refine sum_congr rfl fun i _ => ?_
        rw [Nat.choose_succ_succ', Nat.add_sub_add_right]
        rcases Nat.lt_or_ge i m with h | h
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
          rw [show i + d + 1 - i = d + 1 by omega, show i + d + 1 - (i + 1) = d by omega]; ring
        · rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le h)]; ring
      · simp [pow_succ']
theorem misses_sum (a r m k j : ℕ) : misses a (fun _ => r) m k j =
    ((List.range j).map fun i => m.descFactorial i / i.factorial * (a - r) ^ i * r ^ (m - i)).sum := by
  rw [misses_const]; simp only [Nat.choose_eq_descFactorial_div_factorial]; rfl
attribute [local irreducible] misses
theorem ball_221_39 : misses 256 (255 - ·) 213 (256 - 39) 39 * 2 ^ 435 ≤ 256 ^ 213 := by rw [misses_fast]; decide +kernel
theorem ball_221_49 : misses 256 (255 - ·) 213 (256 - 49) 49 * 2 ^ 340 ≤ 256 ^ 213 := by rw [misses_fast]; decide +kernel
theorem ball_221_60 : misses 256 (255 - ·) 213 (256 - 60) 60 * 2 ^ 258 ≤ 256 ^ 213 := by rw [misses_fast]; decide +kernel
theorem ball_256_39 : misses 256 (255 - ·) 248 (256 - 39) 39 * 2 ^ 531 ≤ 256 ^ 248 := by rw [misses_fast]; decide +kernel
theorem ball_256_49 : misses 256 (255 - ·) 248 (256 - 49) 49 * 2 ^ 425 ≤ 256 ^ 248 := by rw [misses_fast]; decide +kernel
theorem ball_256_60 : misses 256 (255 - ·) 248 (256 - 60) 60 * 2 ^ 331 ≤ 256 ^ 248 := by rw [misses_fast]; decide +kernel
/-- A control: the next exponent fails. -/
theorem ball_sharp : ¬ misses 256 (255 - ·) 248 207 49 * 2 ^ 426 ≤ 256 ^ 248 := by rw [misses_fast]; decide +kernel
theorem ntt_298 : misses (2 ^ 24) (fun _ => 2 ^ 24 - 2 * q) 298 0 256 * 2 ^ 256 ≤ (2 ^ 24) ^ 298 := by rw [misses_sum]; decide +kernel
theorem bounded_four : misses 16 (fun _ => 7) 962 0 256 * 2 ^ 256 ≤ 16 ^ 962 := by rw [misses_sum]; decide +kernel
theorem bounded_two : misses 16 (fun _ => 1) 962 0 256 * 2 ^ 2000 ≤ 16 ^ 962 := by rw [misses_sum]; decide +kernel
theorem rare : Rare := by
  have b (k : ℕ) : 255 - k ≤ 256 := by omega
  have p : 0 < 256 := by omega
  refine ⟨fun m h => ⟨missRate_le p b ball_221_39 ?_, missRate_le p b ball_221_49 ?_, missRate_le p b ball_221_60 ?_⟩,
    fun m h => ⟨missRate_le p b ball_256_39 ?_, missRate_le p b ball_256_49 ?_, missRate_le p b ball_256_60 ?_⟩,
    fun m h => missRate_le (Nat.two_pow_pos 24) (fun _ => Nat.sub_le ..) ntt_298 h,
    fun m h => ⟨missRate_le ?_ (fun _ => ?_) bounded_four ?_, missRate_le ?_ (fun _ => ?_) bounded_two ?_⟩⟩ <;> omega
end Fips204.Count
