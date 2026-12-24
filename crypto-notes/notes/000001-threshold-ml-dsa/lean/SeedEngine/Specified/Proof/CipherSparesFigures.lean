import SeedEngine.Specified.Statement.Cipher
/-! The figures for a cipher in counter mode. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common

theorem capQ_le (b : ℕ) : (capQ b : ℝ) ≤ b + b / 128 + 257 := by
  have : ((b / 128 : ℕ) : ℝ) ≤ b / 128 := by exact_mod_cast Nat.cast_div_le (α := ℝ) (m := b) (n := 128)
  rw [capQ]; push_cast; linarith

set_option exponentiation.threshold 500 in
theorem namePrice_le {a b c : ℕ} {B : ℝ} (h : (a + b + c : ℝ) ≤ B) :
    namePrice [capQ a, capQ b, capQ c] ≤ (B + B / 128 + 771) ^ 2 / 2 ^ 128 := by
  have one (x : ℕ) : (1 : ℝ) ≤ capQ x := by exact_mod_cast (by unfold capQ; omega : 1 ≤ capQ x)
  have x₁ := one a
  have x₂ := one b
  have x₃ := one c
  have s : (capQ a : ℝ) + capQ b + capQ c ≤ B + B / 128 + 771 := by linarith [capQ_le a, capQ_le b, capQ_le c]
  have tiny : (1 : ℝ) / 2 ^ 390 ≤ 1 / 2 / 2 ^ 128 := by norm_num
  simp only [namePrice, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  generalize (capQ a : ℝ) = x at *
  generalize (capQ b : ℝ) = y at *
  generalize (capQ c : ℝ) = z at *
  have k : x * (x - 1) + y * (y - 1) + z * (z - 1) + 3 ≤ (B + B / 128 + 771) ^ 2 :=
    le_trans (b := (x + y + z) ^ 2) (by nlinarith [mul_nonneg (by linarith : 0 ≤ x) (by linarith : 0 ≤ y + z), mul_nonneg (by linarith : 0 ≤ y) (by linarith : 0 ≤ z)])
      (pow_le_pow_left₀ (by linarith) s 2)
  have := div_le_div_of_nonneg_right k (by positivity : (0 : ℝ) ≤ 2 ^ 128)
  generalize (1 : ℝ) / 2 ^ 390 = ε at *
  generalize (2 : ℝ) ^ 128 = D at *
  ring_nf at this tiny ⊢
  linarith

set_option exponentiation.threshold 500 in
theorem blockFigures : BlockFigures := by
  refine ⟨fun b => ?_, fun b h => by unfold capQ; omega, fun n h => ?_, fun a b c e h₁ h₂ h => ?_, fun x hx a b c h => ?_, ?_⟩
  · have : (b : ℝ) ≤ 128 * (b / 128 : ℕ) + 127 := by exact_mod_cast (by omega : b ≤ 128 * (b / 128) + 127)
    have p : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    rw [capQ, show (q : ℝ) = 8380417 by norm_num [q]]
    push_cast
    linarith
  · have a : (12 : ℝ) * ((n + 11) / 12 : ℕ) ≤ n + 11 := by exact_mod_cast (by omega : 12 * ((n + 11) / 12) ≤ n + 11)
    have b : (n : ℝ) ≤ 8 * (n / 8 : ℕ) + 7 := by exact_mod_cast (by omega : n ≤ 8 * (n / 8) + 7)
    have c : (8192 : ℝ) ≤ n := by exact_mod_cast h
    linarith
  · refine (namePrice_le le_rfl).trans ?_
    have p : (0 : ℝ) ≤ a + b + c := by positivity
    generalize (a + b + c : ℝ) = B at *
    have low : (2 : ℝ) ^ 35 / 2 ^ 128 ≤ 1 / 2 ^ e :=
      le_of_eq_of_le (by norm_num) (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two h₂))
    rw [div_eq_mul_one_div (1.03 : ℝ)]
    generalize (1 : ℝ) / 2 ^ e = u at *
    have k : (B + B / 128 + 771) ^ 2 ≤ 1.02 * B ^ 2 + 2 ^ 35 / 100 := by nlinarith [sq_nonneg (B - 180000)]
    have := div_le_div_of_nonneg_right k (by positivity : (0 : ℝ) ≤ 2 ^ 128)
    norm_num at this h low ⊢
    linarith
  · have hb : (a + b + c : ℝ) ≤ x.1 := by exact_mod_cast h
    refine (namePrice_le hb).trans_lt ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> norm_num
  · norm_num [namePrice, capQ]

end SeedEngine.Specified.Proof
