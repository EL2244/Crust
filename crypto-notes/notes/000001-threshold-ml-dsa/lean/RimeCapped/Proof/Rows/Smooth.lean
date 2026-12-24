import RimeCapped.Proof.Rows.Plan
import RimeCapped.Proof.Rows.SmoothSum
/-! # Few matrices are not good -/
namespace RimeCapped.Rows
open Real Finset Common Common.Smoothing

theorem widths : ∀ r ∈ rows, (0 < r.b1 ∧ r.b1 ≤ 1216) ∧ (0 < r.bA ∧ r.bA ≤ 64677) ∧ 0 < r.bB ∧ r.bB ≤ 64677 := by decide
theorem le_share {b B : ℕ} {v : ℝ} (h : 0 < b ∧ b ≤ B) (v0 : 0 ≤ v) (hv : v * B ≤ 0.14 * 2 ^ 40) : v ≤ 0.14 * (2 ^ 40 / b) := by
  have b0 : (0 : ℝ) < b := by exact_mod_cast h.1
  have b1 : (b : ℝ) ≤ B := by exact_mod_cast h.2
  rw [← mul_div_assoc, le_div_iff₀ b0]
  exact (mul_le_mul_of_nonneg_left b1 v0).trans hv

/-- The bound for any row and choices whose smoothed variances are at least 126,000,000 and 2,380,000. -/
theorem smooth_of (ρ : RimeCapped.Row) (κ : Choice) (h1 : 126000000 ≤ κ.ζ * ρ.V1) (hA : 2380000 ≤ κ.ζ * ρ.VA)
    (hB : 2380000 ≤ κ.ζ * ρ.VB) (hε : 1 / 2 ^ 1500 ≤ κ.ε) :
    mean (unif Common.Mat) (fun A => ind ¬ RimeCapped.Good ρ κ A) ≤ .ofReal (1 / 2 ^ 300) := by
  have split : (1 / 2 ^ 1800 : ℝ) = 1 / 2 ^ 300 * (1 / 2 ^ 1500) := by rw [div_mul_div_comm, one_mul, ← pow_add]
  refine markov_unif (fun A => epsA A 126000000 2380000) (fun A => epsA_nonneg A (by norm_num) (by norm_num)) _
    (b := 1 / 2 ^ 1500) (by positivity) (fun A hA' I => (le_trans (epsM_mono _ ?_ ?_) hA').trans hε)
    (((mean_eps_le (by norm_num)).trans avgBound_le).trans_eq split)
  all_goals
    have a2 : ∀ p, (2380000 : ℝ) ≤ κ.ζ * Row.var I p := fun p => by unfold Row.var; split_ifs; exacts [hB, hA]
    rintro (i | i)
  exacts [dualVar_pos (lt_of_lt_of_le (by norm_num) h1), dualVar_pos (lt_of_lt_of_le (by norm_num) (a2 _)),
    dualVar_anti (by norm_num [blocks]) h1, dualVar_anti (by norm_num [blocks]) (a2 _)]

theorem smooth : Smooth := fun r hr t n f => by
  obtain ⟨h1, hA, hB⟩ := widths r hr
  exact smooth_of _ _ (le_share h1 (by norm_num) (by norm_num)) (le_share hA (by norm_num) (by norm_num))
    (le_share hB (by norm_num) (by norm_num)) le_rfl
end RimeCapped.Rows
