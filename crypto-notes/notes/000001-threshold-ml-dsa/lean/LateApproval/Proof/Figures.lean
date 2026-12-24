import LateApproval.Statement.Bound
import MoulinTables.Proof.Join
import MoulinTables.Proof.Two.Figures
import Common.Ladder.Main

/-! # The bound in numbers -/
set_option exponentiation.threshold 800
noncomputable section
namespace LateApproval
open Real MoulinTables MoulinCores.Join
open MoulinCores (bits smoothFactor)

theorem most_pos (r : Row) : 0 < most r := exp_pos _
theorem most_le (r : Row) : most r ≤ 0.5879 := by
  have h := sum_le_exp_of_nonneg (x := 0.5314) (by norm_num) 6
  refine (exp_le_exp.2 (neg_le_neg (level_ge r))).trans ?_
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
  exact le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial]) h
theorem rest_gt (r : Row) : 0.412 < 1 - most r := by linarith [most_le r]
theorem rest_pos (r : Row) : 0 < 1 - most r := by linarith [rest_gt r]
theorem added_pos (h m : ℕ) : 0 < added h m := by
  have := bits_pos 512; have := bits_pos 490; have := bits_pos 300
  simp only [added]; positivity
theorem inv_rest (r : Row) : 1 / (1 - most r) ≤ 2 ^ (1.28 : ℝ) := by
  have b : bits 0.28 ≤ 0.824 := bits_le 7 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : bits 1.28 = bits 0.28 / 2 ^ (1 : ℕ) := by rw [show (1.28 : ℝ) = 0.28 + (1 : ℕ) by norm_num, bits_add]
  have p := bits_pos 1.28
  have i : (2 : ℝ) ^ (1.28 : ℝ) = 1 / bits 1.28 := by rw [bits, rpow_neg two_pos.le, one_div, inv_inv]
  rw [i]
  exact one_div_le_one_div_of_le p (by have := rest_gt r; rw [e]; norm_num at *; linarith)
theorem factor_le (r : Row) {Q : ℕ} (hQ : Q ≤ 2 ^ 65) : smoothFactor ^ (3 * Q) * exp (Q * r.loss) ≤ 2 ^ (extra r - 1.28) := by
  cases r
  case three => exact (Join.factor_le hQ).trans_eq (by norm_num [extra])
  all_goals exact (factor_le_of hQ (loss_le _) (by norm_num) (b := 0.21) (by norm_num)).trans_eq (by norm_num [extra])
theorem bound_le (r : Row) {Q : ℕ} (h m : ℕ) (a : ℝ) {x : ℝ} (hQ : Q ≤ 2 ^ 65) (hx : 0 ≤ x) : bound r Q h m x ≤ numbers r Q h m a x := by
  have y : 0 ≤ x + added h m := add_nonneg hx (added_pos h m).le
  have r0 := rest_pos r
  have one : 1 ≤ 1 / (1 - most r) := by rw [le_div_iff₀ r0]; linarith [most_pos r]
  refine add_le_add_right ?_ _
  have pw : ((x + added h m) / (1 - most r)) ^ (1 - 1 / 256 : ℝ) ≤ 2 ^ (1.28 : ℝ) * (2 ^ (a / 256) * max (x + added h m) (bits a)) := by
    rw [div_eq_mul_one_div, mul_comm]
    exact (mul_rpow_le one y (by norm_num)).trans (mul_le_mul (inv_rest r) (power_le y) (by positivity) (by positivity))
  calc _ ≤ 2 ^ (extra r - 1.28) * (2 ^ (1.28 : ℝ) * (2 ^ (a / 256) * max (x + added h m) (bits a))) :=
        mul_le_mul (factor_le r hQ) pw (by positivity) (by positivity)
    _ = _ := by rw [← mul_assoc, ← mul_assoc, ← rpow_add two_pos, ← rpow_add two_pos]; congr 2; ring
theorem within {y e x : ℝ} {r : Row} {Q h m : ℕ} (hQ : Q ≤ 2 ^ 65) (hx : 0 ≤ x) (le : y ≤ e + bound r Q h m x) : Within y e r Q h m x :=
  ⟨le, fun a => le.trans (add_le_add_right (bound_le r h m a hQ hx) _)⟩
theorem figures : Figures := by
  refine ⟨rest_gt, fun r Q h m a x hQ hx => bound_le r h m a hQ hx, fun h m hh hm => ?_⟩
  have a : (h : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hh
  have b : (m : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hm
  simp only [added, bits_ofNat 512, bits_ofNat 490, bits_ofNat 300, bits_ofNat 210]
  calc _ ≤ ((2 : ℝ) ^ 128 + 2 ^ 22 * (2 ^ 128 + 1)) ^ 2 * (1 / 2 ^ 512) + (2 ^ 128 + 2 ^ 22 * (2 ^ 128 + 1)) * (2 ^ 128 + 1) * (1 / 2 ^ 490) + 1 / 2 ^ 300 := by
        gcongr
    _ ≤ _ := by norm_num
theorem floors : Floors := by
  refine ⟨fun r hr Q h m => ?_, fun r hr => ?_, ?_, ?_⟩
  · have := bits_pos 217; have := bits_pos 299; have := bits_pos 333; have := bits_pos 490
    have f : r.farBits = 160 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> rfl
    have e : bits 159 = 2 * bits 160 := by rw [bits_ofNat 159, bits_ofNat 160]; norm_num
    have : 0 ≤ ((m : ℝ) + 1) * bits 333 := by positivity
    have : 0 ≤ ((h : ℝ) + 2 ^ 18 * (m + 1)) * (m + 1) * bits 490 := by positivity
    simp only [Row.floor, f, e]; linarith
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp only [Row.floor, Row.farBits, bits_ofNat 217, bits_ofNat 299, bits_ofNat 333, bits_ofNat 490, bits_ofNat 526,
      bits_ofNat 700, bits_ofNat 199, bits_ofNat 204] <;> norm_num
  · simp only [added, bits_ofNat 512, bits_ofNat 490, bits_ofNat 300, bits_ofNat 200]; norm_num
  · simp only [added, bits_ofNat 512, bits_ofNat 490, bits_ofNat 300, bits_ofNat 199]; norm_num
theorem toLattices : ToLattices := by
  intro y e r Q h m B w
  have k := (Common.Ladder.Main.keyOnlyForgery .rom true Common.Stock.key 55 B).1 Common.Ladder.Main.worlds.1.1
  have z : 0 ≤ Common.World.rom.nma65 true B + added h m := add_nonneg ENNReal.toReal_nonneg (added_pos h m).le
  have := rest_pos r; have := one_le_smoothFactor
  refine ⟨w.1.trans ?_, fun a => (w.2 a).trans ?_⟩
  · unfold bound; gcongr
  · unfold numbers; gcongr

end LateApproval
