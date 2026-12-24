import LargeTables.Proof.Signer.Verdict
import LargeTables.Statement.Honest
import MoulinTables.Proof.Honest.Pass
import MoulinTables.Proof.TableBounds
import MoulinTables.Proof.Shifts

/-! # The verdict passes often -/
noncomputable section
namespace LargeTables.Signer
open Common Common.KeyOnly Finset Function Real MoulinTables
open MoulinTables.Honest (mean_kept level_three bits_le bits_pos)
open MoulinCores (Chal bits)
open scoped ENNReal

theorem pass_at (hv : Verdict) {s : Pair} {c : Chal} (hc : Fit c) (hν : ShortShift (shift c s)) (x : Pair) (D : Long) :
    .ofReal (0.575 * Honest.kept .three widest (logRatio .three (shift c s) x)) ≤
      mean inner fun y => ind ((kitAt s x c D y.1 y.2).Passes (index D)) := by
  obtain ⟨⟨r0, -⟩, h⟩ := (hv s x c hc hν).2 D
  set rate := passRate D
  set θ := logRatio .three (shift c s) x
  have ε := bits_le (x := 40.4) (n := 20) (by norm_num)
  have low : 0.576 ≤ rate := by
    refine le_trans ?_ r0
    have w := Ends.widest_le
    have l := level_three
    have : (1 - 0.017 : ℝ) ^ 32 ≤ exp (-0.017) ^ 32 := pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (-0.017 : ℝ)]) _
    rw [← exp_nat_mul] at this
    exact le_trans (by norm_num) (this.trans (exp_le_exp.2 (by push_cast; linarith)))
  have f (y : ℝ) (hy : 0 ≤ y) : 0.575 * y ≤ rate * y * (1 - bits 40.4) := by
    have : 0.575 ≤ rate * (1 - bits 40.4) := by norm_num at ε ⊢; nlinarith [bits_pos 40.4]
    nlinarith
  have e : (mean inner fun y => ind ((kitAt s x c D y.1 y.2).Passes (index D))) =
      (do pure (kitAt s x c D (← unif (Fin (2 ^ 20))) (← Row.three.coin)) : PMF Kit).toOuterMeasure {κ | κ.Passes (index D)} := by
    rw [← mean_ind, mean_inner]; simp only [mean_bind', mean_pure']
  rw [e]
  refine ENNReal.ofReal_le_of_le_toReal ?_
  unfold Honest.kept
  split_ifs with k
  · obtain ⟨-, b, c'⟩ := h k.1
    rcases le_total θ (Row.three.level - bits 15) with t | t
    · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans ((f _ (exp_pos _).le).trans (b t))
    · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans ((f _ (exp_pos _).le).trans (c' t k.2))
  · rw [mul_zero]; exact ENNReal.toReal_nonneg

theorem passRate_of (hv : Verdict) (hs : Shifts) (ht : TableBounds) : PassRate := by
  intro p key c h1 h2 hkey hc
  have hν := hs key.2 c h1 h2 hkey hc
  rw [← mean_ind]
  simp only [Vault.answer, mean_bind', mean_pure', Vault.Passes, update_self, Set.mem_setOf_eq]
  calc _ ≤ ENNReal.ofReal 0.575 * .ofReal 0.999 := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.ofReal_le_ofReal (by norm_num)
    _ ≤ mean Row.three.table fun x => .ofReal 0.575 * .ofReal (Honest.kept .three widest (logRatio .three (shift c key.2) x)) := by
        rw [mean_mul]; exact mul_le_mul_right (mean_kept ht .three hν (Ends.widest_le.trans (show (0.01165 : ℝ) ≤ 0.0294 by norm_num))) _
    _ ≤ _ := mean_mono _ fun x _ => le_mean _ fun μ _ => by
        rw [← ENNReal.ofReal_mul (by norm_num), mean_number key.2 x c]
        exact le_mean _ fun D _ => by simpa only [kitAt_number] using pass_at hv hc hν x D

theorem passRate' : PassRate := passRate_of verdict shifts tableBounds

end LargeTables.Signer
