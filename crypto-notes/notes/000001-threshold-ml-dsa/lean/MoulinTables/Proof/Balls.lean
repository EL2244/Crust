import MoulinTables.Proof.Plan
import MoulinTables.Proof.Mean
import Common.Tools.Subgaussian

/-! # Most functions on seeds give picks of small mean excess -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Finset Function Classical Real
open MoulinCores (Chal bits)
open scoped ENNReal

namespace Balls
/-- The first 48 bytes of a uniform answer are uniform. -/
theorem mean_seed (φ : Seed → ℝ≥0∞) : mean (unif Out) (fun o => φ fun i => o (i.castLE (by norm_num))) = mean (unif Seed) φ := by
  let e : Seed × (Fin 208 → Fin 256) ≃ Out := Fin.appendEquiv 48 208
  rw [← mean_unif_congr e, mean_unif_prod]
  refine mean_congr _ fun a _ => (mean_congr _ fun b _ => congrArg φ (funext fun i => ?_)).trans (mean_const ..)
  exact Fin.append_left a b i
/-- The first admitted value among `n` independent ones. -/
theorem first_le (φ : Out → Chal) (g : Chal → ℝ) (m δ : ℝ≥0∞)
    (h : mean (unif Out) (fun o => if Admitted (φ o) then .ofReal (g (φ o)) else 0) ≤ mean (unif Out) (fun o => ind (Admitted (φ o))) * m + δ) (n : ℕ) :
    mean (unif (Fin n → Out)) (fun o => .ofReal (((List.ofFn fun j => φ (o j)).find? fun c => decide (Admitted c)).elim 0 g)) ≤ m + n * δ := by
  induction n with
  | zero => exact (mean_le _ fun o _ => by simp).trans (zero_le (a := m + _))
  | succ n ih =>
    rw [← mean_unif_congr (Fin.consEquiv fun _ => Out), mean_unif_prod]
    calc _ ≤ mean (unif Out) fun a => (if Admitted (φ a) then .ofReal (g (φ a)) else 0) + ind (¬ Admitted (φ a)) * (m + n * δ) := by
          refine mean_mono _ fun a _ => ?_
          simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.find?_cons]
          by_cases e : Admitted (φ a)
          · simp [e]
          · simpa [e, ind] using ih
      _ ≤ mean (unif Out) (fun o => ind (Admitted (φ o))) * m + δ + mean (unif Out) (fun o => ind (¬ Admitted (φ o))) * (m + n * δ) := by
          rw [mean_add, mean_mul_const]; gcongr
      _ ≤ (mean (unif Out) (fun o => ind (Admitted (φ o))) + mean (unif Out) (fun o => ind (¬ Admitted (φ o)))) * m + δ + 1 * (n * δ) := by
          rw [mul_add, add_mul, add_right_comm _ _ δ, add_assoc (_ + δ)]
          gcongr
          exact mean_ind_le_one ..
      _ = _ := by rw [mean_ind_add_not]; push_cast; ring

variable (s : Pair)
/-- The excess at an admitted challenge, less its bound in the mean. -/
def gap (o : Out) : ℝ := if Admitted (sampleInBall o) then excess (shift (sampleInBall o) s) - bits 61.4 else 0
variable {s}
theorem goal_le : bits 61.4 ≤ 1 := (Mean.bits_le (x := 61.4) (n := 0) (by norm_num)).trans (by norm_num)
theorem gap_moment (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (hk : KeyTest s) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    mean (unif Out) (fun o => .ofReal (exp (t * gap s o))) ≤ .ofReal (exp (t ^ 2)) := by
  have b := Mean.bits_pos 61.4
  set a := mean (unif Out) fun o => ind (Admitted (sampleInBall o))
  have avg : mean (unif Out) (fun o => if Admitted (sampleInBall o) then .ofReal (excess (shift (sampleInBall o) s)) else 0) ≤ a * .ofReal (bits 61.4) := by
    have e := mul_mean_given ballLaw Admitted fun c => .ofReal (excess (shift c s))
    rw [← mean_ind, ballLaw, mean_map', mean_map'] at e
    exact e ▸ mul_le_mul_right (meanExcess s h1 h2 hk) _
  have one (o : Out) : ENNReal.ofReal (exp (t * gap s o)) + .ofReal t * (ind (Admitted (sampleInBall o)) * .ofReal (bits 61.4)) ≤
      .ofReal (1 + t ^ 2) + .ofReal t * if Admitted (sampleInBall o) then .ofReal (excess (shift (sampleInBall o) s)) else 0 := by
    have x0 := Mean.excess_nonneg (shift (sampleInBall o) s)
    have x1 : excess (shift (sampleInBall o) s) ≤ 1 := Mean.excess_le_one (ν := (scale (sampleInBall o) s.1, scale (sampleInBall o) s.2))
      (size_scale_challenge_int o h1) (size_scale_challenge_int o h2)
    unfold gap ind
    split_ifs
    · rw [one_mul, ← ENNReal.ofReal_mul t0, ← ENNReal.ofReal_mul t0, ← ENNReal.ofReal_add (exp_pos _).le (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have g1 := goal_le
      generalize excess (shift (sampleInBall o) s) = x, bits 61.4 = m at *
      have y : |x - m| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have z : |t * (x - m)| ≤ 1 := by rw [abs_mul, abs_of_nonneg t0]; exact mul_le_one₀ t1 (abs_nonneg _) y
      have w := (abs_le.1 (abs_exp_sub_one_sub_id_le z)).2
      have v : (t * (x - m)) ^ 2 ≤ t ^ 2 := by
        rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg t) ((sq_le_one_iff_abs_le_one _).2 y)
      linarith
    · simp only [mul_zero, exp_zero, zero_mul, add_zero]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg t))
  have sum := mean_mono (unif Out) fun o _ => one o
  rw [mean_add, mean_add, mean_mul, mean_mul, mean_mul_const, mean_const] at sum
  have fin : ENNReal.ofReal t * (a * .ofReal (bits 61.4)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (mean_ind_ne_top _ _) ENNReal.ofReal_ne_top)
  exact ((ENNReal.add_le_add_iff_right fin).1 (sum.trans (by gcongr))).trans (ENNReal.ofReal_le_ofReal (by linarith [add_one_le_exp (t ^ 2)]))
theorem unif_balls : unif (Seed → Out) = Subgaussian.pi fun _ : Seed => unif Out := PMF.ext fun y => by
  simp only [Subgaussian.pi_apply, unif_apply, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]
theorem seeds : (Fintype.card Seed : ℝ) = 2 ^ 384 := by
  have := congrArg ENNReal.toReal card_Seed
  simpa using this
/-- A function whose gaps have a small sum is good. -/
theorem good_of_sum {ball : Seed → Out} (h : ∑ σ, gap s (ball σ) ≤ Fintype.card Seed * (1 / 2 ^ 74)) : GoodBall s ball := by
  have b := Mean.bits_pos 61.4
  refine (le_of_eq ?_).trans ((first_le (fun o => sampleInBall (ball fun i => o (i.castLE (by norm_num)))) (fun c => excess (shift c s))
    (.ofReal (bits 61.4)) (.ofReal (1 / 2 ^ 74)) ?_ 16).trans ?_)
  · simp only [pickOf, firstAdmitted, List.ofFn_eq_map]
  · rw [mean_seed fun σ => if Admitted (sampleInBall (ball σ)) then .ofReal (excess (shift (sampleInBall (ball σ)) s)) else 0,
      mean_seed fun σ => ind (Admitted (sampleInBall (ball σ))), ← mean_mul_const, ← mean_add_const, mean_unif, mean_unif]
    refine ENNReal.div_le_div_right ?_ _
    have l (σ : Seed) : (if Admitted (sampleInBall (ball σ)) then ENNReal.ofReal (excess (shift (sampleInBall (ball σ)) s)) else 0) =
        .ofReal (if Admitted (sampleInBall (ball σ)) then excess (shift (sampleInBall (ball σ)) s) else 0) := by split_ifs <;> simp
    have r (σ : Seed) : ind (Admitted (sampleInBall (ball σ))) * .ofReal (bits 61.4) + .ofReal (1 / 2 ^ 74) =
        .ofReal ((if Admitted (sampleInBall (ball σ)) then bits 61.4 else 0) + 1 / 2 ^ 74) := by
      unfold ind
      split_ifs
      · rw [one_mul, ENNReal.ofReal_add b.le (by positivity)]
      · simp
    simp only [l, r]
    rw [← ENNReal.ofReal_sum_of_nonneg fun σ _ => by split_ifs; exacts [Mean.excess_nonneg _, le_rfl],
      ← ENNReal.ofReal_sum_of_nonneg fun σ _ => by positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sub_le_iff_le_add', ← sum_sub_distrib]
    refine (le_of_eq (sum_congr rfl fun σ _ => ?_)).trans h
    unfold gap; split_ifs <;> simp
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add b.le (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := Mean.le_goal
    norm_num at *; linarith
end Balls
open Balls

theorem mostBalls : MostBalls := fun s h1 h2 hk => by
  have m := Subgaussian.markov (unif (Seed → Out)) (fun ball => ∑ σ, gap s (ball σ)) (t := 1 / 2 ^ 75) (by positivity)
    (Fintype.card Seed * (1 / 2 ^ 74))
  rw [← mean_ind]
  refine (mean_mono _ fun ball _ => ?_).trans (m.trans ?_)
  · split_ifs with e
    · exact (ind_neg (not_not.2 (good_of_sum e))).le
    · exact ind_le_one _
  · simp only [mul_sum, Subgaussian.ofReal_exp_sum]
    rw [unif_balls, Subgaussian.mean_pi_prod (fun _ : Seed => unif Out) fun _ o => .ofReal (exp (1 / 2 ^ 75 * gap s o))]
    refine (mul_le_mul_right (prod_le_prod' fun σ _ => gap_moment h1 h2 hk (by positivity) (by norm_num)) _).trans ?_
    rw [← Subgaussian.ofReal_exp_sum, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, sum_const, card_univ, nsmul_eq_mul, seeds, bits,
      rpow_def_of_pos two_pos]
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
    have := log_two_lt_d9
    have big : (2 : ℝ) ^ 160 ≤ 2 ^ 384 := pow_le_pow_right₀ one_le_two (by norm_num)
    generalize (2 : ℝ) ^ 384 = n at big ⊢
    norm_num at this big ⊢; linarith

end MoulinTables
