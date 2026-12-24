import Graupel.Proof.GPlanWitRun
import Graupel.Proof.GammaGame
import Graupel.Proof.GammaSpec
open Graupel.Rejection Shared.MldsaGraupel
noncomputable section
namespace Graupel.Proof.Gamma
open Classical Function Common Real
open Graupel.Proof.Games
open Graupel.Proof.Figures (coin)
open Graupel.Proof.Sign (Engine flags printed)
open scoped ENNReal

theorem weight_le {c : Challenge} (hc : GoodChallenge c) (k) : |(autocorrelation c k : ℝ)| ≤ 12 := by
  by_cases h : k = 0
  · simp [autocorrelation, h]
  · exact_mod_cast hc.2.2.1 k h
theorem slope_pos : 0 < Rejection.slope := by norm_num [Rejection.slope]
theorem tilt_near {c : Challenge} (hc : GoodChallenge c) {y} (hy : Box y) : |exp (-Rejection.slope * ∑ k, autocorrelation c k * y k) - 1| ≤ 1 / 2 ^ 18 := by
  have sum : |∑ k, (autocorrelation c k : ℝ) * y k| ≤ 128 * (12 * 43) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ (12 * 43) fun k _ => ?_).trans_eq (by simp))
    rw [abs_mul]; exact mul_le_mul (weight_le hc k) (hy k) (abs_nonneg _) (by norm_num)
  have small : |-Rejection.slope * ∑ k, (autocorrelation c k : ℝ) * y k| ≤ 1 / 2 ^ 19 := by
    rw [abs_mul, abs_neg, abs_of_pos slope_pos]
    exact (mul_le_mul_of_nonneg_left sum slope_pos.le).trans (by norm_num [Rejection.slope])
  exact (abs_exp_sub_one_le (small.trans (by norm_num))).trans (by linarith)
theorem coin_eq {g x : ℝ} (hx : 0 < x) (h : max g 0 * x ≤ 1) (b) :
    Figures.coin (g * x) b = .ofReal (if b then max g 0 * x else 1 - max g 0 * x) := by
  have e : min (ENNReal.ofReal (g * x)) 1 = .ofReal (max g 0 * x) := by
    rw [← min_eq_left (ENNReal.ofReal_le_one.2 h), max_mul_of_nonneg _ _ hx.le, zero_mul, ENNReal.ofReal_max, ENNReal.ofReal_zero,
      max_eq_left zero_le]
  cases b
  · simp only [Figures.coin, Shared.MldsaGraupel.Rime.coin, PMF.ofFintype_apply, e, Bool.false_eq_true, if_false]
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
  · simp only [Figures.coin, Shared.MldsaGraupel.Rime.coin, PMF.ofFintype_apply, e, if_true]
theorem sum_update (v y : Fin 128 → ℝ) (k t) : ∑ i, v i * update y k t i = ∑ i, v i * update y k 0 i + v k * t := by
  have e (i) : v i * update y k t i = v i * update y k 0 i + if i = k then v k * t else 0 := by
    by_cases h : i = k
    · subst h; simp
    · simp [h]
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ k)]
theorem top_le {c : Challenge} (hc : GoodChallenge c) {g : ℝ} (hg : g ≤ 2 / 3) {y} (hy : Box y) :
    max g 0 * exp (-Rejection.slope * ∑ k, autocorrelation c k * y k) ≤ 0.67 :=
  (mul_le_mul (max_le hg (by norm_num)) (sub_le_iff_le_add.1 (abs_le.1 (tilt_near hc hy)).2) (exp_pos _).le
    (by norm_num)).trans (by norm_num)
theorem Curved.step {H ε w} (h : Curved H ε w) {E : Engine} (hg : ∀ l, E.g l ≤ 2 / 3) {c} (hc : GoodChallenge c) (l b) :
    Curved (H + 3.11 * (12 * Rejection.slope) ^ 2) (ε + 4e-7 * (12 * Rejection.slope) ^ 2) fun r => w r * shows E c l b r := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun y => f y * if b then max (E.g l) 0 * exp (-Rejection.slope * ∑ k, autocorrelation c k * y k) else
    1 - max (E.g l) 0 * exp (-Rejection.slope * ∑ k, autocorrelation c k * y k), fun y hy => ⟨?_, fun k => ((hf y hy).2 k).mul ?_⟩⟩
  · have f0 : 0 ≤ f y := by simpa using ((hf y hy).2 0 _ (hy 0)).1
    rw [ENNReal.ofReal_mul f0, ← (hf y hy).1, ← coin_eq (exp_pos _) ((top_le hc (hg l) hy).trans (by norm_num))]; rfl
  · have e (t) : max (E.g l) 0 * exp (-Rejection.slope * ∑ i, autocorrelation c i * update y k t i) =
        max (E.g l) 0 * exp (-Rejection.slope * ∑ i, autocorrelation c i * update y k 0 i) * exp (-(Rejection.slope * autocorrelation c k * t)) := by
      rw [sum_update, mul_assoc, ← exp_add]; congr 2; ring
    have A : 0 ≤ max (E.g l) 0 * exp (-Rejection.slope * ∑ i, autocorrelation c i * update y k 0 i) := by positivity
    cases b
    · refine (between_down A ?_ (by norm_num [Rejection.slope]) fun t ht => (e t).ge.trans (top_le hc (hg l) (hy.update k ht))).congr
        fun t _ => congrArg (1 - ·) (e t)
      rw [abs_mul, abs_of_pos slope_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right (weight_le hc k) slope_pos.le
    · exact ((between_up A).mono (by positivity) (by positivity)).congr fun t _ => e t

theorem factor : Factor := fun C E hC hb hg a B => by
  have := adapt (E := E) (N := C.tries) _ _ _
    (fun n => Curved (n * (3.11 * (12 * Rejection.slope) ^ 2)) (n * (4e-7 * (12 * Rejection.slope) ^ 2)))
    (fun n w hn ⟨f, hf⟩ => Curved.ratio ⟨f, fun y hy => ⟨(hf y hy).1, fun k => ((hf y hy).2 k).mono ?_ ?_⟩⟩ hb a)
    (fun n w c l b hc hw => by simpa only [Nat.cast_succ, add_mul, one_mul] using hw.step hg hc l b) (B ()) 0 (fun _ => 1)
    (Nat.zero_le _) ⟨fun _ => 1, fun _ _ => ⟨ENNReal.ofReal_one.symm, fun _ => by
      simpa using between_up (A := 1) (b := 0) zero_le_one⟩⟩
  · simp only [one_mul] at this
    rw [flags_eq, flags_eq, zero_add, ← ENNReal.toReal_ofReal (r := 2 ^ (0.0001 : ℝ)) (by positivity), ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (mean_ne_top _ _ _)) this
  all_goals
    have : (n : ℝ) ≤ 2 ^ 60 := by exact_mod_cast hn.trans hC
    exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num [Rejection.slope])

theorem capped : Capped := fun E K Z dS c cert l => by
  obtain ⟨ok, top, -⟩ := Plan.concluded cert Plan.Wit.zero_keyed Plan.Wit.zero_rounded
  have e : (Plan.acts Z dS 0 0).g 0 ⟨_, Sign.cok_chal⟩ l = (Plan.engine Z dS E).g l := by
    have z (k) : (Plan.engine Z dS E).rounding 0 0 k = 0 := by
      show ((0 : ℤ) : ℝ) - gammaCentre 0 k = 0
      simp [Plan.Wit.centre_zero]
    refine (mul_div_assoc ..).trans ?_
    show exp (-(Rejection.slope * ∑ k, autocorrelation Sign.Ball.chal k * (Plan.engine Z dS E).rounding 0 0 k)) * _ = _
    simp only [z, mul_zero, Finset.sum_const_zero, neg_zero, exp_zero, one_mul]
    rfl
  exact ⟨e ▸ ok.g0 0 _ l, (e ▸ top 0 _ l).trans (by norm_num)⟩
theorem planned : Planned := fun C E K Z dS c hC hb cert a B =>
  (factor C _ hC hb (fun l => (capped E K Z dS c cert l).2.trans (by norm_num)) a B).trans
    (add_le_add_left (by simp only [printed]; positivity) _)
theorem atPrinted : Printed := fun C E K Z dS c hC hb cert one =>
  Plan.atPrinted C E K Z dS c hC cert hb (planned C E K Z dS c hC hb cert) one
end Graupel.Proof.Gamma
