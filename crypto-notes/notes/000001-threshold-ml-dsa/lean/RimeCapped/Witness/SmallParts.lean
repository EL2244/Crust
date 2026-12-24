import RimeCapped.Witness.Claims
import RimeCapped.Witness.SmallGrid
import RimeCapped.Witness.Peak
import RimeCapped.Proof.Books
import Common.Smoothing.Proof.Image
/-! # The small row: grids, smoothing and admission -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset MeasureTheory ProbabilityTheory Real Common Row
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball
variable {m : ℕ}

theorem small_dA : (small m).dA = 16368 := show 523776 / 32 = 16368 by norm_num
theorem small_dB : (small m).dB = 4092 := show 523776 / 32 / 4 = 4092 by norm_num
theorem grid_le {d : ℕ} {v : ℝ} (hd : d ∣ 8380416) (h : (3 / 4 * d) ^ 2 ≤ v) (a : ℝ) : normaliser d v a ≤ (1 + 1 / 2 ^ 14) / d :=
  (normaliser_le hd (by norm_num) h a).trans (by gcongr; exact delta_small)
theorem small_coarse {e : ℝ} (he : e ≤ 1 / 4) (a : ℝ) : normaliser (small m).dA ((small m).VA - e * (small m).VB) a ≤ 1.001 / 16368 := by
  rw [small_dA]
  refine (grid_le (by norm_num) ?_ a).trans (by norm_num)
  change _ ≤ 16368 ^ 2 - e * 8184 ^ 2
  push_cast; linarith
theorem small_fine {e : ℝ} (he : e = 0 ∨ e = 1 / 4) (a : ℝ) : normaliser (small m).dB ((small m).fineVar e) a ≤ (1 + 1 / 2 ^ 14) / 4092 := by
  rw [small_dB]
  refine (grid_le (by norm_num) ?_ a).trans_eq (by norm_num)
  change _ ≤ (1 - e) * 8184 ^ 2 * (16368 ^ 2 - 8184 ^ 2) / (16368 ^ 2 - e * 8184 ^ 2)
  rcases he with rfl | rfl <;> norm_num
theorem small_rate : (0.06 : ℝ) ≤ (16 * ((32 : ℕ+) : ℕ) / (q * (1.001 / 16368))) ^ 1536 := by
  have : (3 / 50 : ℚ) ≤ (998 / 999) ^ 1536 := by decide +kernel
  have := (Rat.cast_le (K := ℝ)).2 this
  rw [Rat.cast_pow] at this
  refine (le_trans (by norm_num) this).trans (pow_le_pow_left₀ (by norm_num) ?_ _)
  rw [show (((32 : ℕ+) : ℕ) : ℝ) = 32 from by norm_num [show ((32 : ℕ+) : ℕ) = 32 from rfl]]
  norm_num [q]
theorem small_power {N : ℝ} (h0 : 0 ≤ N) (h : N ≤ (1 + 1 / 2 ^ 14) / 4092) (hm : 1 ≤ m) :
    (1 + 1 / 2 ^ 20) * N ^ (6 * m) ≤ (1.001 / 4092) ^ (6 * m) := by
  calc (1 + 1 / 2 ^ 20) * N ^ (6 * m) ≤ (1 + 1 / 2 ^ 20) ^ (6 * m) * N ^ (6 * m) := by
        gcongr; exact le_self_pow₀ (by norm_num) (by omega)
    _ ≤ _ := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left h (by norm_num)).trans (by norm_num)) _

theorem small_certified : Smoothing.certified (16767 ^ 2) (1651 ^ 2) 440 = true := by decide +kernel
theorem small_good : mean (unif Mat) (fun A => ind ¬ Good (small m) smallChoice A) ≤ .ofReal (1 / 2 ^ 200) := by
  have hm := Smoothing.certified_sound (by norm_num) (by norm_num) small_certified
  refine Smoothing.markov_unif (fun A => Smoothing.epsA A ((16767 ^ 2 : ℚ) : ℝ) ((1651 ^ 2 : ℚ) : ℝ))
    (fun A => Smoothing.epsA_nonneg A (by norm_num) (by norm_num)) _ (b := 1 / 2 ^ 240) (by positivity) (fun A hA I => le_trans ?_ hA)
    (((Smoothing.mean_eps_le (by norm_num)).trans hm).trans_eq (by rw [div_mul_div_comm, one_mul, ← pow_add]))
  have v (p : Place) : (8184 : ℝ) ^ 2 ≤ var (ρ := small m) I p := by
    unfold var; split_ifs
    exacts [le_rfl, show (8184 : ℝ) ^ 2 ≤ 16368 ^ 2 by norm_num]
  refine Smoothing.epsM_mono _ ?_ ?_ <;> rintro (i | i)
  · exact Smoothing.dualVar_pos (show (0 : ℝ) < 1 / 2 * 24000 ^ 2 by norm_num)
  · exact Smoothing.dualVar_pos (mul_pos (show (0 : ℝ) < 1 / 2 by norm_num) (lt_of_lt_of_le (by norm_num) (v _)))
  · exact Smoothing.dualVar_anti (v := ((16767 ^ 2 : ℚ) : ℝ)) (by norm_num) (show _ ≤ (1 / 2 : ℝ) * 24000 ^ 2 by norm_num)
  · refine Smoothing.dualVar_anti (v := ((1651 ^ 2 : ℚ) : ℝ)) (by norm_num) (show _ ≤ (1 / 2 : ℝ) * _ from ?_)
    have := v (finProdFinEquiv i)
    push_cast; linarith

theorem small_nu {c : Challenge} (hc : Peak 2401 c) (I : Places m) (x : Centre) :
    10 ^ 5 * nu (ρ := small m) I c x ^ 2 ≤ 0.105 * energy x.1 + 0.9 * energy x.2 := by
  have v (p : Place) : (8184 : ℝ) ^ 2 ≤ var (ρ := small m) I p := by
    unfold var; split_ifs
    exacts [le_rfl, show (8184 : ℝ) ^ 2 ≤ 16368 ^ 2 by norm_num]
  have h1 : ∑ i, ((small m).shift c x).1 i * ((small m).shift c x).1 i / (small m).V1 = energy (scale c x.1) / 4 / 24000 ^ 2 := by
    rw [energy, sum_div, sum_div]
    exact sum_congr rfl fun i _ => show (1 - 1 / 2) * scale c x.1 i * ((1 - 1 / 2) * scale c x.1 i) / 24000 ^ 2 = scale c x.1 i ^ 2 / 4 / 24000 ^ 2 by ring
  have h2 : ∑ p, ((small m).shift c x).2 p * ((small m).shift c x).2 p / var (ρ := small m) I p ≤ energy (scale c x.2) / 4 / 8184 ^ 2 := by
    rw [energy, sum_div, sum_div]
    refine sum_le_sum fun p _ => (div_le_div_of_nonneg_left (mul_self_nonneg _) (by norm_num) (v p)).trans_eq ?_
    exact show (1 - 1 / 2) * scale c x.2 p * ((1 - 1 / 2) * scale c x.2 p) / 8184 ^ 2 = scale c x.2 p ^ 2 / 4 / 8184 ^ 2 by ring
  have p1 := hc.lift x.1; have p2 := hc.lift x.2
  have := energy_nonneg x.1; have := energy_nonneg x.2
  unfold nu Row.inner
  rw [sq_sqrt (add_nonneg (h1.symm ▸ div_nonneg (div_nonneg (energy_nonneg _) (by norm_num)) (by norm_num))
    (sum_nonneg fun p _ => div_nonneg (mul_self_nonneg _) (le_trans (by norm_num) (v p)))), h1]
  linarith
theorem small_admissible {c : Challenge} (hc : Peak 2401 c) (I : Places m) : Admissible (ρ := small m) I c := by
  have (n : ℕ) (a : ℝ) : IsProbabilityMeasure (normal n a) := by unfold normal; infer_instance
  refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (exp_le_exp.2 (show _ ≤ (7000 : ℝ) from ?_))).trans_eq (by simp; rfl)
  have := small_nu hc I x
  change 10 ^ 5 * _ - (0.105 * energy x.1 + 0.9 * energy x.2 - 7000) ≤ _
  linarith
end RimeCapped.Wit
