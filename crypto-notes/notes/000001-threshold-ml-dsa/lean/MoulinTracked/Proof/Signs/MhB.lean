import Moulin.Model.Renyi.Adaptive
import Moulin.Proof.Renyi.HermMehlerAll
open Moulin.Proof.Renyi

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped Nat NNReal ENNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ξ : Type} [Fintype Ξ]

lemma mehler_cont (ρ τ : ℝ) : Continuous (fun y => mehler ρ y τ) := by
  unfold mehler; fun_prop

lemma int_mehler_He {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (τ : ℝ) (k : ℕ) :
    ∫ y, mehler ρ y τ * He k y ∂γ1 = ρ ^ k * He k τ := by
  have hk : (√(k ! : ℝ)) ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast Nat.factorial_pos k)
  have eHe : ∀ y, He k y = √(k ! : ℝ) * h k y := fun y => by unfold h; field_simp
  simp_rw [eHe]
  have e2 : (fun y => mehler ρ y τ * (√(k ! : ℝ) * h k y)) = fun y => √(k ! : ℝ) * (mehler ρ y τ * h k y) := by
    funext y; ring
  rw [e2, integral_const_mul, herm_mehlerint ρ τ k hρ0 hρ1]
  ring

lemma integrable_mehler_He {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (τ : ℝ) (k : ℕ) :
    Integrable (fun y => mehler ρ y τ * He k y) γ1 := by
  have hb := fun y => herm_mehlerbdd ρ y τ hρ0 hρ1
  have hHe : Integrable (He k) γ1 := by
    have := (herm_hmem k 1).1
    rw [ENNReal.coe_one] at this
    exact memLp_one_iff_integrable.1 this
  refine hHe.bdd_mul (c := (√(1 - ρ ^ 2))⁻¹ * Real.exp (τ ^ 2 / 2))
    (mehler_cont ρ τ).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (hb y).1]
  exact (hb y).2

lemma srcF_eq (S : Src Ξ ι) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (u : ι → ℝ) :
    S.F ρ u = S.Ex (fun x => ∏ i, mehler ρ (u i) (x i / ρ)) := by
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  have key : ∀ x : ι → ℝ, Nd (1 - ρ ^ 2) (u - x) = Nd 1 u * ∏ i, mehler ρ (u i) (x i / ρ) :=
    fun x => by
      have := Nd_x hρ2 (U := (1 : Matrix ι ι ℝ)) (by simp) (fun _ => true) (fun i => x i / ρ) u
      have e1 : ρ • Moulin.Proof.Renyi.flip (fun _ => true) ((1 : Matrix ι ι ℝ) *ᵥ fun i => x i / ρ) = x := by
        funext i; simp [Moulin.Proof.Renyi.flip, sgn]; field_simp
      have e2 : ((1 : Matrix ι ι ℝ)ᵀ *ᵥ Moulin.Proof.Renyi.flip (fun _ => true) u) = u := by
        funext i; simp [Moulin.Proof.Renyi.flip, sgn]
      rw [e1, e2] at this; exact this
  have hN := (Nd_pos one_pos u).ne'
  unfold Src.F Src.Ex
  rw [div_eq_iff hN, sum_mul]
  refine sum_congr rfl fun ξ _ => ?_
  dsimp only
  rw [key]; ring

theorem int_F_He (S : Src Ξ ι) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (m : ι → ℕ) :
    Integrable (fun u => S.F ρ u * ∏ i, He (m i) (u i)) (γ ι) ∧
    ∫ u, S.F ρ u * ∏ i, He (m i) (u i) ∂(γ ι) =
      ρ ^ (∑ i, m i) * S.Ex (fun x => ∏ i, He (m i) (x i / ρ)) := by
  have e : ∀ u, S.F ρ u * ∏ i, He (m i) (u i) =
      ∑ ξ, S.w ξ * ∏ i, (mehler ρ (u i) (S.x ξ i / ρ) * He (m i) (u i)) := fun u => by
    rw [srcF_eq S hρ hρ1, Src.Ex, sum_mul]
    refine sum_congr rfl fun ξ _ => ?_
    rw [prod_mul_distrib]; ring
  have hint : ∀ ξ, Integrable (fun u : ι → ℝ => ∏ i, (mehler ρ (u i) (S.x ξ i / ρ) * He (m i) (u i)))
      (γ ι) := fun ξ => by
    unfold γ
    exact Integrable.fintype_prod (f := fun i y => mehler ρ y (S.x ξ i / ρ) * He (m i) y)
      fun i => integrable_mehler_He hρ.le hρ1 _ _
  simp_rw [e]
  refine ⟨integrable_finsetSum _ fun ξ _ => (hint ξ).const_mul _, ?_⟩
  rw [integral_finsetSum _ fun ξ _ => (hint ξ).const_mul _]
  unfold Src.Ex
  rw [mul_sum]
  refine sum_congr rfl fun ξ _ => ?_
  rw [integral_const_mul]
  have h2 : ∫ u : ι → ℝ, ∏ i, (mehler ρ (u i) (S.x ξ i / ρ) * He (m i) (u i)) ∂(γ ι) =
      ∏ i, (ρ ^ m i * He (m i) (S.x ξ i / ρ)) := by
    unfold γ
    rw [integral_fintype_prod_eq_prod (f := fun i y => mehler ρ y (S.x ξ i / ρ) * He (m i) y)]
    exact prod_congr rfl fun i _ => int_mehler_He hρ.le hρ1 _ _
  rw [h2, prod_mul_distrib, prod_pow_eq_pow_sum]
  ring

end MoulinTracked.Proof.Signs
