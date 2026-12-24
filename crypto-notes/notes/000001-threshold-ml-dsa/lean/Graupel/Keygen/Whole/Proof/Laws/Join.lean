import Graupel.Keygen.Whole.Proof.Laws.Plan
/-! # Key generation: the steps on the laws of the tuple, joined -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Common
open scoped ENNReal

namespace Join
/-- A lower power of 2 is smaller by a factor that is at least linear in the gap. -/
theorem two_rpow_gap {a b : ℝ} (h : a ≤ b) : (2 : ℝ) ^ a * (1 + 0.69 * (b - a)) ≤ 2 ^ b := by
  have l : (0.69 : ℝ) ≤ Real.log 2 := le_trans (by norm_num) Real.log_two_gt_d9.le
  have e : (2 : ℝ) ^ b = 2 ^ a * Real.exp (Real.log 2 * (b - a)) := by
    rw [← Real.rpow_def_of_pos two_pos, ← Real.rpow_add two_pos]; congr 1; ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _)
  have := Real.add_one_le_exp (Real.log 2 * (b - a))
  nlinarith [mul_le_mul_of_nonneg_right l (sub_nonneg.2 h)]

theorem outer : (2 : ℝ) ^ (-78 : ℝ) + (2 ^ (-200 : ℝ) + (2 ^ (-200 : ℝ) + 2 ^ (-13.5 : ℝ))) ≤ 2 ^ (-13.4 : ℝ) := by
  have h1 := two_rpow_gap (a := -78) (b := -13.4) (by norm_num)
  have h2 := two_rpow_gap (a := -200) (b := -13.4) (by norm_num)
  have h3 := two_rpow_gap (a := -13.5) (b := -13.4) (by norm_num)
  have h0 := Real.rpow_nonneg zero_le_two (-13.4 : ℝ)
  generalize (2 : ℝ) ^ (-78 : ℝ) = u at *
  generalize (2 : ℝ) ^ (-200 : ℝ) = v at *
  generalize (2 : ℝ) ^ (-13.5 : ℝ) = w at *
  generalize (2 : ℝ) ^ (-13.4 : ℝ) = y at *
  linarith

theorem inner : 640 * (2 : ℝ) ^ (-11.89 : ℝ) + 2 ^ (-70 : ℝ) ≤ 640 * 2 ^ (-11.88 : ℝ) := by
  have h1 := two_rpow_gap (a := -70) (b := -11.88) (by norm_num)
  have h2 := two_rpow_gap (a := -11.89) (b := -11.88) (by norm_num)
  have h0 := Real.rpow_nonneg zero_le_two (-11.88 : ℝ)
  generalize (2 : ℝ) ^ (-70 : ℝ) = u at *
  generalize (2 : ℝ) ^ (-11.89 : ℝ) = v at *
  generalize (2 : ℝ) ^ (-11.88 : ℝ) = y at *
  linarith

theorem exp_mul (a b : ℝ) : ENNReal.ofReal (Real.exp a) * .ofReal (Real.exp b) = .ofReal (Real.exp (a + b)) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos a).le, Real.exp_add]

theorem ratio_joined (P : Public) (x : Place → ℤ) {k k' : ℝ≥0∞} {p p' : PMF ((Place → ℤ) × Gamma)} {q q' : PMF Masked}
    (h : RatioLe k p p') (h' : RatioLe k' q q') : RatioLe (k * k') (joined P x p q) (joined P x p' q') :=
  h.bind fun _ _ => h'.bind_left _
end Join
open Join

theorem laws : Chains → Parts3 → Rounding → OnMasks → OnErrors → Shifts → OnTie → Laws := by
  intro chains parts rounding masks errors shifts tie P x φ narrow bounded le_one
  let ψ (X : Tuple) : ℝ≥0∞ := if Free x X then φ X else 0
  have ψ1 (X : Tuple) : ψ X ≤ 1 := by
    simp only [ψ]; split_ifs
    exacts [le_one X, zero_le_one]
  have ψr (X : Tuple) (h : ψ X ≠ 0) : Rounds x X.gamma := by
    by_contra n
    exact h (if_neg fun f => n f.1)
  have ratio : RatioLe (.ofReal (Real.exp (2 ^ (-13.4 : ℝ)))) (Draw.law.map (tuple P x)) (staged P x false) := by
    have h := ratio_joined P x (rounding x) ((masks P narrow).trans (errors P narrow))
    rw [← (parts P x).1, (parts P x).2] at h
    refine ((chains.1.map (tuple P x)).trans h).mono ?_
    rw [exp_mul, exp_mul, exp_mul]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 outer)
  have same : (fun I : Ideal => if I.Close x then ψ I.tuple else 0) =
      fun I => if I.Close x ∧ Free x I.tuple then φ I.tuple else 0 := funext fun I => by
    simp only [ψ, ite_and]
  calc mean Draw.law (fun f => φ (tuple P x f)) = mean (Draw.law.map (tuple P x)) ψ := by
        rw [mean_map]
        exact mean_congr _ fun f hf => (if_pos (chains.2 P x f hf)).symm
    _ ≤ _ := ratio.mean_le ψ
    _ ≤ _ := by
        refine mul_le_mul_right ((shifts P x ψ narrow bounded ψ1 ψr).trans (ENNReal.rpow_le_rpow ?_ (by norm_num))) _
        refine (mul_le_mul_right (tie P x ψ narrow ψ1) _).trans ?_
        rw [← mul_assoc, exp_mul, same]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 inner)) _
end Graupel.Keygen.Whole
