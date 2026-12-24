import MoulinTables.Statement.Two.Claims
import MoulinCores.Proof.Join.Figures

/-! # The bound in numbers, in two rounds -/
noncomputable section
namespace MoulinTables
open Real MoulinCores.Join
open MoulinCores (bits smoothFactor)

theorem bits_four : bits 0.4 ≤ 0.7579 := bits_le 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem bits_tenth : bits 0.1 ≤ 0.9331 := bits_le 1 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem level_ge (r : Row) : 0.5314 ≤ r.level := by
  have root {v y : ℝ} (h : v ≤ y ^ 2) (hy : 0 ≤ y) : √v ≤ y := sqrt_le_iff.2 ⟨hy, h⟩
  have a : 0 < √(8 / 3 : ℝ) ∧ √(8 / 3 : ℝ) ≤ 1.633 := ⟨by positivity, root (by norm_num) (by norm_num)⟩
  have b : 0 < √(6.8 / 3 : ℝ) ∧ √(6.8 / 3 : ℝ) ≤ 1.5056 := ⟨by positivity, root (by norm_num) (by norm_num)⟩
  cases r <;> simp only [Row.level, Row.v₁, Row.v₂, Row.step₁, Row.k₁, Row.k₂, Row.n] <;>
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)] <;> generalize √(8 / 3 : ℝ) = x at * <;> generalize √(6.8 / 3 : ℝ) = y at * <;>
    norm_num <;> linarith [a.2, b.2]
theorem rate_le (r : Row) : exp (-r.level) ≤ 0.588 := by
  have h := sum_le_exp_of_nonneg (x := 0.5314) (by norm_num) 6
  refine (exp_le_exp.2 (neg_le_neg (level_ge r))).trans ?_
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
  exact le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial]) h
/-- The loss of `2^65` attempts, if `ε_t` is at most `e/2^39`. -/
theorem loss_le_of (r : Row) {e : ℝ} (he : bits r.testBits ≤ e / 2 ^ 39) :
    r.loss ≤ 1.01 * 0.588 * (0.7579 / 8 + 0.9331 / 8 + (e + 0.0002) ^ 2 / 32 * 1.7136) / 2 ^ 65 := by
  have b61 : bits 61.4 ≤ 0.7579 / 2 ^ 61 := by
    rw [show (61.4 : ℝ) = 0.4 + (61 : ℕ) by norm_num, bits_add]; gcongr; exact bits_four
  have b68 : bits 68.1 ≤ 0.9331 / 2 ^ 68 := by
    rw [show (68.1 : ℝ) = 0.1 + (68 : ℕ) by norm_num, bits_add]; gcongr; exact bits_tenth
  have hp := rate_le r
  have p0 := exp_pos (-r.level)
  have t0 := bits_pos r.testBits; have := bits_pos 61.4; have := bits_pos 68.1; have := bits_pos 52; have := bits_pos 100
  simp only [Row.loss]
  generalize exp (-r.level) = p at hp p0
  have hq : p / (2 * (1 - p)) ≤ 0.7136 := by rw [div_le_iff₀ (by linarith)]; linarith
  have q0 : 0 ≤ p / (2 * (1 - p)) := div_nonneg p0.le (by linarith)
  have hε : bits r.testBits + bits 52 + 2 * bits 68.1 + bits 100 ≤ (e + 0.0002) / 2 ^ 39 := by
    rw [bits_ofNat 100, bits_ofNat 52]; norm_num at *; linarith
  calc _ ≤ (1.01 : ℝ) * 0.588 * (2 * (0.7579 / 2 ^ 61) / 256 + 0.9331 / 2 ^ 68 + 256 * ((e + 0.0002) / 2 ^ 39) ^ 2 * (1 + 0.7136)) := by gcongr
    _ = _ := by ring
theorem loss_le (r : Row) : r.loss ≤ 0.144 / 2 ^ 65 := by
  have b39 : bits 39.4 ≤ 0.7579 / 2 ^ 39 := by
    rw [show (39.4 : ℝ) = 0.4 + (39 : ℕ) by norm_num, bits_add]; gcongr; exact bits_four
  have : bits r.testBits ≤ bits 39.4 := rpow_le_rpow_of_exponent_le one_le_two (by cases r <;> norm_num [Row.testBits])
  exact (loss_le_of r (this.trans b39)).trans (by norm_num)
/-- The factor at the cap, from a bound on the loss. -/
theorem factor_le_of {r : Row} {Q : ℕ} {l b : ℝ} (hQ : Q ≤ 2 ^ 65) (hl : r.loss ≤ l / 2 ^ 65) (l0 : 0 ≤ l) (hb : l + 0.0001 ≤ 0.693 * b) :
    smoothFactor ^ (3 * Q) * exp (Q * r.loss) ≤ 2 ^ b := by
  have h : (Q : ℝ) ≤ 2 ^ 65 := by exact_mod_cast hQ
  have h1 : (Q : ℝ) * r.loss ≤ l :=
    calc (Q : ℝ) * r.loss ≤ Q * (l / 2 ^ 65) := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
      _ ≤ 2 ^ 65 * (l / 2 ^ 65) := by gcongr
      _ = _ := by field_simp
  have h2 : ((3 * Q : ℕ) : ℝ) / 2 ^ 108 ≤ 3 * 2 ^ 65 / 2 ^ 108 := by push_cast; gcongr
  calc _ ≤ exp (((3 * Q : ℕ) : ℝ) / 2 ^ 108) * exp (Q * r.loss) := by gcongr; exact smoothFactor_pow_le _
    _ ≤ _ := by
      rw [← exp_add, rpow_def_of_pos two_pos]
      have := log_two_gt_d9
      refine exp_le_exp.2 ?_
      norm_num at *; nlinarith
/-- From `2^-a` on, the power `1 - 1/256` costs at most `a/256` bits. -/
theorem power_le {y a : ℝ} (hy : 0 ≤ y) : y ^ (1 - 1 / 256 : ℝ) ≤ 2 ^ (a / 256) * max y (bits a) := by
  have m0 : 0 < max y (bits a) := lt_max_of_lt_right (bits_pos a)
  calc _ ≤ max y (bits a) ^ (1 - 1 / 256 : ℝ) := rpow_le_rpow hy (le_max_left ..) (by norm_num)
    _ = max y (bits a) ^ (-(1 / 256) : ℝ) * max y (bits a) := by rw [← rpow_add_one m0.ne']; congr 1; ring
    _ ≤ bits a ^ (-(1 / 256) : ℝ) * max y (bits a) :=
      mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos (bits_pos a) (le_max_right ..) (by norm_num)) m0.le
    _ = _ := by rw [bits, ← rpow_mul two_pos.le]; congr 2; ring

theorem Two.inNumbers (h₀ : Two.Unforgeable) : Two.InNumbers := by
  intro p C C' Q A h m a ok hC hf hQ calls
  have y : 0 ≤ Two.endTerm C C' Q A h m := add_nonneg ENNReal.toReal_nonneg (by have := bits_pos 512; positivity)
  refine (h₀ p C C' Q A h m ok hC hf hQ calls).trans (add_le_add_right ?_ _)
  calc _ ≤ 2 ^ (0.21 : ℝ) * (2 ^ (a / 256) * max (Two.endTerm C C' Q A h m) (bits a)) :=
        mul_le_mul (factor_le_of hQ (loss_le _) (by norm_num) (by norm_num)) (power_le y) (by positivity) (by positivity)
    _ = _ := by rw [← mul_assoc, ← rpow_add two_pos]

end MoulinTables
