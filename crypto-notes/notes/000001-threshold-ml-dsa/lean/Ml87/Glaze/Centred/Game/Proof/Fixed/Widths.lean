import Ml87.Glaze.Common.Tools.GaussMass
import Ml87.Glaze.Common.Tools.LatticeSum
import Ml87.Glaze.Centred.Game.Proof.Fixed.Variance
import Ml87.Glaze.Steps.Proof.Moment
-- A copy of `Glaze.Centred.Game.Proof.Fixed.Widths` at the constants of ML-DSA-87.
/-! # Control: two widths miss the table on a centred row -/
noncomputable section
namespace Glaze.Game.Fixed
open Finset Real Common Common.Gauss

theorem four_le_ratio {A B : ℝ} (A0 : 0 < A) (A1 : A ≤ (2 ^ 18) ^ 15) (AB : 1.2 * A ≤ B) :
    4 ≤ (A⁻¹ ^ 256) ^ (16384 : ℝ) / (B⁻¹ ^ 256) ^ (16384 - 1 : ℝ) := by
  have B0 : 0 < B := by linarith
  have a : log A ≤ 270 * log 2 := (log_le_log A0 A1).trans_eq (by rw [log_pow, log_pow]; norm_num; ring)
  have b := log_le_log (by positivity) AB
  have c : log 2 ≤ 4 * log 1.2 := (log_le_log two_pos (show 2 ≤ (1.2 : ℝ) ^ 4 by norm_num)).trans_eq (by rw [log_pow]; norm_num)
  rw [log_mul (by norm_num) A0.ne'] at b
  rw [rpow_def_of_pos (by positivity), rpow_def_of_pos (by positivity), ← exp_sub, ← log_le_iff_le_exp (by norm_num), log_pow, log_pow, log_inv, log_inv,
    show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
  push_cast
  linarith [log_two_gt_d9]

theorem far_of {β : Type} {p q : PMF β} {x : β} {A B : ℝ} (z1 : p x = .ofReal (A⁻¹ ^ 256)) (z2 : q x = .ofReal (B⁻¹ ^ 256)) (A0 : 0 < A)
    (A1 : A ≤ (2 ^ 18) ^ 15) (AB : 1.2 * A ≤ B) : ¬ renyi 16384 p q ≤ .ofReal (exp (16383 * 2 ^ (-81.7 : ℝ))) := fun le => by
  have B0 : 0 < B := by linarith
  have t : p x ^ (16384 : ℝ) / q x ^ (16384 - 1 : ℝ) ≤ _ := (ENNReal.le_tsum x).trans le
  rw [z1, z2, ENNReal.ofReal_rpow_of_pos (pow_pos (inv_pos.2 A0) _), ENNReal.ofReal_rpow_of_pos (pow_pos (inv_pos.2 B0) _),
    ← ENNReal.ofReal_div_of_pos (rpow_pos_of_pos (pow_pos (inv_pos.2 B0) _) _), ENNReal.ofReal_le_ofReal_iff (exp_pos _).le] at t
  have u : exp (16383 * 2 ^ (-81.7 : ℝ)) ≤ exp 1 := exp_le_exp.2 ((mul_le_mul_of_nonneg_left (Glaze.Proof.two_rpow_le 81 (by norm_num)) (by norm_num)).trans (by norm_num))
  exact absurd (((four_le_ratio A0 A1 AB).trans (t.trans u)).trans_lt exp_one_lt_d9) (by norm_num)

theorem twoWidthsMiss : TwoWidthsMiss := by
  intro ρ h c le
  obtain ⟨V, -, hV⟩ := dev_mem (x := 0) (κ := 0) h
  have gap : 1.5 * (ρ.checked 0 0).dev 8 ≤ (ρ.checked 0 0).dev 7 := by
    have v := (Nat.cast_le (α := ℝ)).2 ((by decide +kernel : ∀ ρ ∈ rows, ρ.dev₀ ≠ 0 →
      9 * (Spec.variance ρ (Spec.part ρ 8)).1 * (Spec.variance ρ (Spec.part ρ 7)).2 ≤ 4 * (Spec.variance ρ (Spec.part ρ 7)).1 * (Spec.variance ρ (Spec.part ρ 8)).2) ρ h c)
    have p (b) : (0 : ℝ) < (Spec.variance ρ b).2 := Nat.cast_pos.2 (variance_pos h b).2
    refine (abs_le_of_sq_le_sq' ?_ (by linarith [(hV 7).2.2.1])).2
    rw [mul_pow, dev_eq h, dev_eq h, ← mul_div_assoc, div_le_div_iff₀ (p _) (p _)]
    push_cast at v
    linarith
  set σ := (ρ.checked 0 0).dev
  have e : (ρ.sized { ρ.size with dev₀ := 0 }).devs = fun i => σ ((fun p => if p.val = 7 then 8 else p) i.divNat) := funext fun i => by
    rw [Row.devs]
    generalize i.divNat = p
    fin_cases p <;> rfl
  have pos (p) : 0 < σ p := by linarith [(hV p).2.2.1]
  have θ (p) : 0 < theta (σ p) 0 := theta_pos (pos p) 0
  have zero (τ : Fin (15 * 256) → ℝ) (s : Fin 15 → Fin 15) (e : τ = fun i => σ (s i.divNat)) : gaussVec τ 0 = .ofReal ((∏ p, theta (σ (s p)) 0)⁻¹ ^ 256) := by
    rw [e, gaussVec, indep_apply, prod_congr rfl fun i _ => gauss_apply (pos _).ne' 0 _, ← ENNReal.ofReal_prod_of_nonneg fun _ _ => div_nonneg (rho_pos ..).le (θ _).le]
    refine congrArg _ ((finProdFinEquiv.symm.prod_comp fun y : Fin 15 × Fin 256 => rho (σ (s y.1)) ((0 : ℤ) - 0) / theta (σ (s y.1)) 0).trans ?_)
    simp [rho, prod_pow, Fintype.prod_prod_type]
  have d : delta 1 ≤ 2⁻¹ ^ 2 := (delta_le_rpow (k := 2) one_pos (by nlinarith [pi_gt_three]) (by nlinarith [pi_gt_three, log_two_lt_d9])).trans (by norm_num)
  have r : √(2 * π) ≤ 3 := sqrt_le_iff.2 ⟨by norm_num, by linarith [pi_le_four]⟩
  have r0 := sqrt_nonneg (2 * π)
  have up (p) : theta (σ p) 0 ≤ σ p * √(2 * π) * 1.25 :=
    (theta_mem one_pos (by linarith [(hV p).2.2.1]) 0).2.trans (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (pos p).le r0))
  refine far_of (zero _ (fun p => if p.val = 7 then 8 else p) e) (zero ρ.devs id (funext fun _ => rfl)) (prod_pos fun _ _ => θ _)
    ((prod_le_prod₀ (g := fun _ => 2 ^ 18) (fun _ _ => (θ _).le) fun p _ => (up _).trans (by
      linarith [mul_le_mul (hV (if p.val = 7 then 8 else p)).2.2.2 r r0 (by norm_num)])).trans_eq (by rw [prod_const, card_fin])) ?_ le
  simp only [← mul_prod_erase _ _ (mem_univ (7 : Fin 15)), ← mul_assoc]
  refine mul_le_mul ?_ (le_of_eq (prod_congr rfl fun p hp => by
    rw [if_neg (show ¬ p.val = 7 from fun e => ne_of_mem_erase hp (Fin.ext e))]; rfl)) (prod_nonneg fun _ _ => (θ _).le) (θ _).le
  have := le_theta_zero (pos 7)
  have := up 8
  show 1.2 * theta (σ 8) 0 ≤ theta (σ 7) 0
  nlinarith

end Glaze.Game.Fixed
