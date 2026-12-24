import Cost.Statement.Ladder
import Common.Ladder.Proof.Wide
import Common.Tools.GaussMass
import Common.Tools.StatDist
/-! # Tails of the discrete Gaussian near 0, and of the value that is added to a stock coefficient to make it -/
noncomputable section
namespace Cost.Ladder
open Classical Common Common.Ladder Common.Gauss Finset Real
open scoped ENNReal
variable {a u : ℝ}

/-- Past T + 1, each mass is at most ρ(T) times the mass T places nearer. -/
theorem gauss_past (ha : a ≠ 0) (hu : u ≤ 1) (T y : ℕ) :
    gauss a u ((T + 1 : ℕ) + y) ≤ .ofReal (rho a T) * gauss a u ((1 + y : ℕ) : ℤ) := by
  rw [gauss_apply ha, gauss_apply ha, ← ENNReal.ofReal_mul (rho_pos _ _).le, ← mul_div_assoc]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (theta_pos' ha u).le)
  rw [rho, rho, rho, ← exp_add, ← add_div]
  refine exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by positivity))
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) T) (show (0 : ℝ) ≤ 1 + y - u by linarith [Nat.cast_nonneg (α := ℝ) y])]
theorem upper_tail (ha : a ≠ 0) (hu : u ≤ 1) (T : ℕ) :
    ∑' x : ℤ, {x : ℤ | ((T + 1 : ℕ) : ℤ) ≤ x}.indicator (gauss a u) x ≤ .ofReal (rho a T) := by
  have up (T : ℕ) (f : ℤ → ℝ≥0∞) : ∑' x : ℤ, {x : ℤ | (T : ℤ) ≤ x}.indicator f x = ∑' y : ℕ, f (T + y) := by
    rw [← _root_.tsum_subtype]
    exact (Equiv.tsum_eq ⟨fun y : ℕ => (⟨T + y, by simp⟩ : {x : ℤ | (T : ℤ) ≤ x}), fun x => (x.1 - T).toNat, fun y => by simp,
      fun x => Subtype.ext (by have : (T : ℤ) ≤ x.1 := x.2; simp only; omega)⟩ fun x => f x.1).symm
  rw [up]
  refine (ENNReal.tsum_le_tsum (gauss_past ha hu T)).trans ?_
  rw [ENNReal.tsum_mul_left]
  exact mul_le_of_le_one_right' ((ENNReal.tsum_comp_le_tsum_of_injective (f := fun y : ℕ => ((1 + y : ℕ) : ℤ))
    (fun _ _ e => by simpa using e) _).trans (gauss a u).tsum_coe.le)
/-- The two tails past T have a mass of at most 2 ρ(T). -/
theorem both_tails (ha : a ≠ 0) (hu : |u| ≤ 1) (T : ℕ) :
    ∑' x : ℤ, {x : ℤ | T < x.natAbs}.indicator (gauss a u) x ≤ 2 * .ofReal (rho a T) := by
  let S := {x : ℤ | ((T + 1 : ℕ) : ℤ) ≤ x}
  calc _ ≤ ∑' x : ℤ, (S.indicator (gauss a u) x + S.indicator (gauss a (-u)) (-x)) :=
        ENNReal.tsum_le_tsum fun x => by
          by_cases h : T < x.natAbs
          · rw [Set.indicator_of_mem (show x ∈ {x : ℤ | T < x.natAbs} from h)]
            by_cases e : ((T + 1 : ℕ) : ℤ) ≤ x
            · rw [Set.indicator_of_mem (show x ∈ S from e)]; exact le_self_add
            · rw [Set.indicator_of_mem (show -x ∈ S from by simp only [S, Set.mem_ofPred_eq]; omega), gauss_neg ha]
              exact le_add_self
          · rw [Set.indicator_of_notMem (show x ∉ {x : ℤ | T < x.natAbs} from h)]; exact zero_le
    _ ≤ _ := by
        rw [ENNReal.tsum_add, show ∑' x : ℤ, S.indicator (gauss a (-u)) (-x) = _ from
          (Equiv.neg ℤ).tsum_eq (S.indicator (gauss a (-u))), two_mul]
        exact add_le_add (upper_tail ha (abs_le.1 hu).2 T) (upper_tail ha (neg_le.1 (abs_le.1 hu).1) T)
theorem slack_anti {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : slack b ≤ slack a := by
  have : a ^ 2 ≤ b ^ 2 := by gcongr
  have e : exp (-2 * π ^ 2 * b ^ 2 / 81) ≤ exp (-2 * π ^ 2 * a ^ 2 / 81) := exp_le_exp.2 (by nlinarith [sq_nonneg π])
  simp only [slack]
  gcongr
/-- The added value has at most ten times the mass of the Gaussian, so its tails have too. -/
theorem tail_rest (ha : 10 ≤ a) (hu : |u| ≤ 1) (T : ℕ) : tail (rest a u) T ≤ 20 * rho a T := by
  have h0 : a ≠ 0 := by linarith
  have s : slack a ≤ 1 / 2 ^ 34 := (slack_anti (by norm_num) ha).trans sizes.1
  have k : (9 : ℝ≥0∞) * .ofReal (1 - slack a)⁻¹ ≤ 10 := by
    rw [show (9 : ℝ≥0∞) = .ofReal 9 by norm_num, show (10 : ℝ≥0∞) = .ofReal 10 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
  have r (x : ℤ) : rest a u x ≤ 10 * gauss a u x := by
    have h1 : rest a u x ≤ 9 * conv nine (rest a u) x := by
      exact_mod_cast (deconvolution.1 4 _ ((deconvolution.2 a u h0).2 _) (.inl (deconvolution.2 a u h0).1)).2.2.1 x
    refine h1.trans ((mul_le_mul_right ((gaussians a u (by linarith)).2.1 x) 9).trans ?_)
    rw [← mul_assoc]; gcongr
  refine ENNReal.toReal_le_of_le_ofReal (by have := rho_pos a T; positivity) ?_
  rw [PMF.toOuterMeasure_apply]
  calc _ ≤ ∑' x : ℤ, 10 * {x : ℤ | T < x.natAbs}.indicator (gauss a u) x := ENNReal.tsum_le_tsum fun x => by
          by_cases e : T < x.natAbs
          · simp only [Set.indicator_of_mem (show x ∈ {x : ℤ | T < x.natAbs} from e)]; exact r x
          · rw [Set.indicator_of_notMem (show x ∉ {x : ℤ | T < x.natAbs} from e)]; exact zero_le
    _ ≤ 10 * (2 * .ofReal (rho a T)) := by rw [ENNReal.tsum_mul_left]; gcongr; exact both_tails h0 hu T
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
/-- Fifteen widths out, the density has fallen under 2^-162. -/
theorem rho_fifteen (ha : 0 < a) {n : ℕ} (hn : a ≤ n) : rho a (15 * n : ℕ) ≤ 1 / 2 ^ 162 := by
  have e : (1 : ℝ) / 2 ^ 162 = exp (-(162 * log 2)) := by
    rw [exp_neg, show (162 : ℝ) = (162 : ℕ) by norm_num, exp_nat_mul, exp_log two_pos, one_div]
  rw [e, rho]
  refine exp_le_exp.2 ?_
  rw [div_le_iff₀ (by positivity)]
  have := log_two_lt_d9
  have sq : a ^ 2 ≤ (n : ℝ) ^ 2 := by gcongr
  push_cast
  nlinarith [sq_nonneg a]
end Cost.Ladder
