import Ml87.Glaze.Joined.Proof.Tools
import Ml87.Glaze.Groups.Proof.Trials.Game
import Ml87.Glaze.Groups.Proof.Trials.Hiding
import Ml87.Glaze.Centred.Game.Proof.Fixed.Top
-- A copy of `Ml87.Glaze.Joined.Proof.Trials.Ideally` for keys on small groups.
/-! # Lemma J2 of proofs/glaze-lean.md on the board -/
noncomputable section
namespace Glaze.Game.Joined.Trials
open Common hiding Vec
open Common.Threshold Common.Gauss Classical Real
open scoped ENNReal

theorem ideal_none : idealTrial none = .ofReal (1 - passing / 6.5) := by
  have p0 := passing_ge
  have i := mean_ind_add_not idealTrial (· = none)
  rw [mean_ind_eq, mean_ideal _ (ind_neg (by simp))] at i
  simp only [reduceCtorEq, not_false_eq_true, ind_pos trivial, mul_one, mean_const] at i
  rw [← passing_eq, ← ENNReal.ofReal_mul (by norm_num), mul_comm, ← div_eq_mul_one_div] at i
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]; exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top i

/-- The factor for a drop, and the weight on the budget. -/
def step : ℝ := 2⁻¹ ^ 85 / (6.5 - passing)
def keptChance : ℝ := passing / 6.5
theorem step_range : 0 ≤ step ∧ step ≤ 1 / 1000 := by
  have p1 := passing_le
  have : (0 : ℝ) < 6.5 - passing := by linarith
  refine ⟨by unfold step; positivity, (div_le_iff₀ this).2 ?_⟩
  have : (2⁻¹ : ℝ) ^ 85 ≤ 1 / 1000 := by norm_num
  linarith
theorem close : Close (.ofReal (1 + step)) (.ofReal (exp (-keptChance / 2))) realTest fun _ => idealTest := fun a h => by
  obtain ⟨s0, s1⟩ := step_range
  have π0 : 0.07 ≤ keptChance := by have := passing_ge; unfold keptChance; rw [le_div_iff₀ (by norm_num)]; linarith
  have π1 : keptChance ≤ 0.16 := by have := passing_le; unfold keptChance; rw [div_le_iff₀ (by norm_num)]; linarith
  refine tested_trials (K := .ofReal (1 + step)) (ENNReal.one_le_ofReal.2 (by linarith)) (ENNReal.ofReal_le_one.2 (exp_le_one_iff.2 (by linarith))) (oneTrial a h).1 (oneTrial a h).2 ?_ _ _
  have e : exp (keptChance / 2) * (1 - keptChance / 2) ≤ 1 := by
    have := add_one_le_exp (-(keptChance / 2))
    calc _ ≤ exp (keptChance / 2) * exp (-(keptChance / 2)) := by gcongr; linarith
      _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have ep := exp_pos (keptChance / 2)
  rw [ideal_none, show passing / 6.5 = keptChance from rfl, ← ENNReal.ofReal_inv_of_pos (exp_pos _), ← exp_neg, neg_div, neg_neg, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (by have : 0 ≤ 1 - keptChance := by linarith
                                         positivity), ← ENNReal.ofReal_add zero_le_two (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  show 1 + (1 - keptChance) * ((1 + step) * exp (keptChance / 2) * 2) ≤ 2 + (1 - keptChance)
  have a1 : (1 - keptChance) * (1 + step) ≤ (1 - keptChance / 2) ^ 2 := by nlinarith
  have a2 : (1 - keptChance) * (1 + step) * exp (keptChance / 2) ≤ 1 - keptChance / 2 := by
    calc _ ≤ (1 - keptChance / 2) ^ 2 * exp (keptChance / 2) := by gcongr
      _ = (1 - keptChance / 2) * (exp (keptChance / 2) * (1 - keptChance / 2)) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by linarith) e
  nlinarith

theorem ideally : Ideally := fun Γ S C n Qt A tests => by
  obtain ⟨s0, s1⟩ := step_range
  have p0 := passing_ge
  have p1 := passing_le
  have π0 : 0 < keptChance := by unfold keptChance; positivity
  have π1 : keptChance ≤ 0.16 := by unfold keptChance; rw [div_le_iff₀ (by norm_num)]; linarith
  have x0 : 0 ≤ advantage₂ (τ := fun _ => idealTest) n C (recast A) := Env.pr_nonneg ..
  have f0 : 0 ≤ trialFactor Qt := (exp_pos _).le
  rcases Nat.eq_zero_or_pos Qt with rfl | pos
  · have : advantage₂ n C A ≤ 1 := Env.pr_le_one ..
    simp only [trialLoss, Nat.cast_zero, neg_zero, zero_div, exp_zero]
    nlinarith [mul_nonneg f0 x0]
  have g := (game_good (ENNReal.one_le_ofReal.2 (by linarith)) (ENNReal.ofReal_ne_zero_iff.2 (exp_pos _))
    (ENNReal.ofReal_le_one.2 (exp_le_one_iff.2 (by linarith))) close n tests A).2 ⌊2 * Qt / keptChance⌋₊
  set D := ⌊2 * Qt / keptChance⌋₊
  have up : (D : ℝ) ≤ 2 * Qt / keptChance := Nat.floor_le (by positivity)
  have low : 2 * Qt / keptChance < D + 1 := Nat.lt_floor_add_one _
  rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_pow (exp_pos _).le, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow zero_le_two,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at g
  refine g.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ x0) ?_)
  · calc (1 + step) ^ D ≤ exp step ^ D := by gcongr; linarith [add_one_le_exp step]
      _ = exp (D * step) := (exp_nat_mul ..).symm
      _ ≤ _ := exp_le_exp.2 ((mul_le_mul_of_nonneg_right up s0).trans_eq (by
          have : (6.5 : ℝ) - passing ≠ 0 := by linarith
          unfold step keptChance; field_simp))
  · have q : (1 : ℝ) ≤ Qt := Nat.one_le_cast.2 pos
    have l : 2 * Qt < (D + 1) * keptChance := (div_lt_iff₀ π0).1 low
    rw [← exp_log two_pos, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, exp_log two_pos, trialLoss]
    refine exp_le_exp.2 ?_
    have := log_two_lt_d9
    nlinarith

theorem recastCounts : RecastCounts := by
  refine ⟨fun Γ τ τ' S n A h x => ⟨Fixed.calls_via (fun y => by cases y <;> first | exact Prog.Calls.call _ | trivial) (h _).1,
    Fixed.calls_via (fun y => by cases y <;> first | exact Prog.Calls.call _ | trivial) (h _).2⟩, fun Γ C Qa on S r _ => ?_⟩
  have : ∀ L ∈ lines, L.N ≤ 9 * L.K := by decide +kernel
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ ((Nat.sub_le ..).trans (this _ (on.2 r)))

end Glaze.Game.Joined.Trials
