import Graupel.Keygen.Quantum.Joins.Statement.Late
import Graupel.Keygen.Quantum.Joins.Proof.Checks.Forms
import Graupel.Keygen.Quantum.Joins.Proof.Checks.Items
import Graupel.Keygen.Quantum.Proof.Ideal.Split
import Graupel.Keygen.Joins.Proof.Engine.Top
/-! # Games 4 to 8 for every program and every later game -/
noncomputable section
namespace Graupel.Keygen.Whole.Joins.Runs.Every
open Classical Finset Function Common _root_.Graupel.Keygen.Joins
open Checks (P')
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk places group

theorem toIdeal_of (front : Front) (plants : Plants) (orders : Orders) (mac : MacCheck) (forms : FormCheck) (tested : Tested)
    (items : ItemCheck) (facts : Facts) (opens : Opens) (mirrors : Mirrors) (run : IdealRun) (start : IdealStart) (chains : Chains) (laws : Laws)
    (valid : Valid) (tails : Tails) (matrix : TailMatrix) : Quantum.Joins.ToIdeal := fun T N C loads D α F A h1 h2 h3 => by
  have fit : Fit T N C := ⟨h1, h2, h3⟩
  set x := Keygen.Joins.Ideal.chance T N C F (tied T N C loads F A)
  have x0 : 0 ≤ x := Env.pr_nonneg ..
  set F1 := ENNReal.ofReal (Real.exp (2 ^ (-13.4 : ℝ))); set F2 := ENNReal.ofReal (Real.exp (640 * 2 ^ (-11.88 : ℝ)))
  set e := ENNReal.ofReal (2 ^ (-133.3 : ℝ))
  let φ (P : Public) (κ : Made) (I : Whole.Ideal) := if I.Close κ.value ∧ Free κ.value I.tuple then worth T N C loads F A P κ I.tuple else 0
  have ideal := start T N C loads D α F A φ fun P κ I m => by
    dsimp only [φ]; split_ifs with c
    · exact run T N C loads D α F A P κ I fit (valid P _ (Join.ideal_support m).1).1 c.1 (Join.ideal_support m).2
    · exact zero_le
  have main : overall T N C loads F A (fun κ f ω R r => ind (r.1 ∧ Right T N C (real κ f) ω R r.2 ∧ Join.Good κ)) ≤
      F1 * (F2 * (.ofReal ((1 + 2 ^ (-160 : ℝ)) * x) + e)) ^ (639 / 640 : ℝ) + .ofReal (2 ^ (-140 : ℝ)) := by
    rw [plants]
    refine (mean_le_add_bad _ (g' := fun P => mean Made.law fun κ =>
      F1 * (F2 * (ind (KeyTest κ.s) * mean (Whole.ideal P κ.value) (φ P κ) + e)) ^ (639 / 640 : ℝ)) (B := fun P => ¬ Narrow P.bits)
      (fun P => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_ind_le_one ..)
      fun P _ narrow => mean_mono _ fun κ _ => (mirrored fit orders facts opens mirrors chains P κ).trans ?_).trans (add_le_add ?_ ?_)
    · by_cases good : Join.Good κ
      · rw [ind_pos good, ind_pos good.2.2, one_mul, one_mul]
        exact laws P _ _ (not_not.1 narrow) good.2.1 (worth_le P κ)
      · rw [ind_neg good, zero_mul]; exact zero_le
    · simp only [mean_mul]
      gcongr
      refine (mean_mono _ fun P _ => mean_rpow_le _ _ (by norm_num) (by norm_num)).trans
        ((mean_rpow_le _ _ (by norm_num) (by norm_num)).trans ?_)
      simp only [mean_mul, mean_add_const]
      gcongr
    · exact (Join.bits_mean fun u => ind (¬ Narrow u)).trans_le matrix
  have all := (front T N C loads D α F A fit).trans_le ((events fit orders tested).trans (add_le_add main (add_le_add (add_le_add
    (add_le_add (mac T N C loads D α F A fit) (forms T N C loads D α F A fit)) (items T N C loads D α F A fit)) tails)))
  have pos (y : ℝ) : (0 : ℝ) ≤ 2 ^ y := by positivity
  rw [← ENNReal.ofReal_add (by positivity) (pos _), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (pos _), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at all
  refine all.trans ?_
  have small : (2 : ℝ) ^ (-140 : ℝ) + 2 ^ (-139.9 : ℝ) ≤ 2 ^ (-138.9 : ℝ) := by
    have : (2 : ℝ) ^ (-138.9 : ℝ) = 2 ^ (-139.9 : ℝ) + 2 ^ (-139.9 : ℝ) := by
      rw [← two_mul, show (-138.9 : ℝ) = 1 + -139.9 by norm_num, Real.rpow_add two_pos, Real.rpow_one]
    rw [this]; gcongr <;> norm_num
  have factor : Real.exp (640 * 2 ^ (-11.88 : ℝ)) * ((1 + 2 ^ (-160 : ℝ)) * x + 2 ^ (-133.3 : ℝ)) ≤
      Real.exp (640 * 2 ^ (-11.87 : ℝ)) * (x + 2 ^ (-133.3 : ℝ)) := by
    have gap := Join.two_rpow_gap (a := -11.88) (b := -11.87) (by norm_num)
    have low : (2 : ℝ) ^ (-160 : ℝ) ≤ 2 ^ (-11.88 : ℝ) := by gcongr <;> norm_num
    have one : Real.exp (640 * 2 ^ (-11.88 : ℝ)) * (1 + 2 ^ (-160 : ℝ)) ≤ Real.exp (640 * 2 ^ (-11.87 : ℝ)) := by
      refine le_trans (mul_le_mul_of_nonneg_left ((add_comm ..).trans_le (Real.add_one_le_exp _)) (Real.exp_pos _).le) ?_
      rw [← Real.exp_add]; gcongr; nlinarith [pos (-11.88)]
    nlinarith [mul_le_mul_of_nonneg_right one x0, mul_le_mul_of_nonneg_right one (pos (-133.3)),
      mul_nonneg (mul_nonneg (Real.exp_pos (640 * 2 ^ (-11.88 : ℝ))).le (pos (-160))) (pos (-133.3))]
  have := Real.rpow_le_rpow (by positivity) factor (show (0 : ℝ) ≤ 639 / 640 by norm_num)
  have := mul_le_mul_of_nonneg_left this (Real.exp_pos (2 ^ (-13.4 : ℝ))).le
  unfold Quantum.Ideal.checks price
  have split : (3 / 2 ^ 230 : ℝ) = 1 / 2 ^ 230 + 2 / 2 ^ 230 := by ring
  have two : 2 / (P' : ℝ) ^ 3 = 1 / P' ^ 3 + 1 / P' ^ 3 := by ring
  rw [split, two]; linarith
end Graupel.Keygen.Whole.Joins.Runs.Every
namespace Graupel.Keygen.Quantum.Joins
open Whole Whole.Joins in
theorem toIdeal : ToIdeal := Runs.Every.toIdeal_of Runs.front Runs.plants Whole.Joins.orders (Runs.macCheck Whole.Joins.orders)
  (Runs.Every.formCheck Whole.Joins.orders) tested (Runs.Every.itemCheck Whole.Joins.orders tested Ideal.splits) facts Whole.Joins.opens
  (Whole.Joins.mirrors Whole.Joins.orders standsIn sameForms sameUploads deals) (Whole.Joins.idealRun Whole.Joins.orders)
  (Whole.Joins.idealStart valid Whole.Joins.spreads) Whole.chains all_laws valid all_tails tailMatrix
end Graupel.Keygen.Quantum.Joins
