import Ml87.Glaze.Moulin.Proof.Engine.HintPi
-- A copy of `Moulin.Proof.Engine.HintLinePost`, cut to what is used here, with no constant changed.
open Common.Gauss
noncomputable section
namespace Moulin.Engine.Hint
open Classical Finset
open scoped ENNReal
open Common (gauss)

theorem gauss_shift {s : ℝ} (hs : s ≠ 0) (u : ℝ) (t : ℤ) : gauss s (u + t) = (gauss s u).map (· + t) := by
  ext z
  have h := Common.Subgaussian.map_equiv_apply (gauss s u) (Equiv.addRight t) z
  rw [show (· + t) = ⇑(Equiv.addRight t) from rfl, h, gauss_apply hs, gauss_apply hs, theta_add_int]
  congr 3
  simp only [Equiv.addRight_symm, Equiv.coe_addRight]
  push_cast; ring

def OnGrid (y : ℝ) : Prop := ∃ z : ℤ, y = z / 2 ^ 160
theorem onGrid_sub (y : ℝ) (x : ℤ) : OnGrid (y - x) ↔ OnGrid y := by
  constructor
  · rintro ⟨z, hz⟩; exact ⟨z + 2 ^ 160 * x, by push_cast; linarith⟩
  · rintro ⟨z, hz⟩; exact ⟨z - 2 ^ 160 * x, by push_cast; linarith⟩
theorem fine_off (s : ℝ) {y : ℝ} (h : ¬ OnGrid y) : fine s y = 0 := by
  rw [fine, PMF.map_apply, ENNReal.tsum_eq_zero]
  exact fun z => if_neg fun hz => h ⟨z, hz⟩
theorem fine_on {s y : ℝ} (hs : s ≠ 0) (h : OnGrid y) :
    fine s y = .ofReal (rho s y / theta (2 ^ 160 * s) 0) := by
  obtain ⟨z, rfl⟩ := h
  have h2 : (2 : ℝ) ^ 160 ≠ 0 := by positivity
  rw [fine, PMF.map_apply, tsum_eq_single z, if_pos rfl, gauss_apply (mul_ne_zero h2 hs)]
  · congr 2
    unfold rho
    generalize (2 : ℝ) ^ 160 = T at h2
    congr 1
    field_simp
    ring
  · intro z' hz'
    refine if_neg fun h => hz' ?_
    exact_mod_cast ((div_left_inj' h2).mp h).symm
theorem rho_posterior {J : Type} [Fintype J] {l a : ℝ} (hl : 0 < l) (ha : 0 < a) (μ : J → ℝ) (hμ : ∀ j, 0 < μ j)
    (χ : J → ℝ) {w : ℝ} (hw : w = (a / l) ^ 2 + ∑ j, μ j) : ∃ E : ℝ, 0 < E ∧ ∀ x : ℝ,
    rho l x * ∏ j, rho (a / √(μ j)) (χ j - x) = E * rho (a * √w⁻¹) (x - w⁻¹ * ∑ j, μ j * χ j) := by
  have hw0 : 0 < w := by
    have := sum_nonneg fun j (_ : j ∈ univ) => (hμ j).le
    rw [hw]; positivity
  refine ⟨Real.exp (-((∑ j, μ j * χ j ^ 2) - (∑ j, μ j * χ j) ^ 2 / w) / (2 * a ^ 2)), Real.exp_pos _, fun x => ?_⟩
  unfold rho
  rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]
  congr 1
  have h1 : ∀ j, -(χ j - x) ^ 2 / (2 * (a / √(μ j)) ^ 2) =
      -(1 / (2 * a ^ 2)) * (μ j * χ j ^ 2) + x / a ^ 2 * (μ j * χ j) - x ^ 2 / (2 * a ^ 2) * μ j := by
    intro j
    have := hμ j
    rw [div_pow, Real.sq_sqrt this.le]
    field_simp
    ring
  have h0 : ∑ j, μ j = w - (a / l) ^ 2 := by linarith
  simp only [h1, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [mul_pow, Real.sq_sqrt (inv_pos.mpr hw0).le, h0]
  field_simp
  ring
theorem posterior {J : Type} [Fintype J] {l a : ℝ} (hl : 0 < l) (ha : 0 < a) (μ : J → ℝ) (hμ : ∀ j, 0 < μ j)
    (χ : J → ℝ) : let v := ((a / l) ^ 2 + ∑ j, μ j)⁻¹
    ∃ K : ℝ≥0∞, ∀ x : ℤ, gauss l 0 x * ∏ j, fine (a / √(μ j)) (χ j - x) =
      K * gauss (a * √v) (v * ∑ j, μ j * χ j) x := by
  intro v
  by_cases hg : ∀ j, OnGrid (χ j)
  · obtain ⟨E, hE, h⟩ : ∃ E : ℝ, 0 < E ∧ ∀ x : ℝ, rho l x * ∏ j, rho (a / √(μ j)) (χ j - x) =
        E * rho (a * √v) (x - v * ∑ j, μ j * χ j) := rho_posterior hl ha μ hμ χ rfl
    have hv : 0 < v := by
      have := sum_nonneg fun j (_ : j ∈ univ) => (hμ j).le
      exact inv_pos.mpr (by positivity)
    have hs : ∀ j, 0 < a / √(μ j) := fun j => div_pos ha (Real.sqrt_pos.mpr (hμ j))
    have hs0 : 0 < a * √v := mul_pos ha (Real.sqrt_pos.mpr hv)
    have ht : ∀ j, 0 < theta (2 ^ 160 * (a / √(μ j))) 0 := fun j => theta_pos (by have := hs j; positivity) _
    have hT := prod_pos fun j (_ : j ∈ univ) => ht j
    have h0 := theta_pos hl 0
    have h1 := theta_pos hs0 (v * ∑ j, μ j * χ j)
    refine ⟨.ofReal (E * theta (a * √v) (v * ∑ j, μ j * χ j) / (theta l 0 * ∏ j, theta (2 ^ 160 * (a / √(μ j))) 0)),
      fun x => ?_⟩
    rw [prod_congr rfl fun j _ => fine_on (hs j).ne' ((onGrid_sub _ x).mpr (hg j)), gauss_apply hl.ne',
      gauss_apply hs0.ne', ← ENNReal.ofReal_prod_of_nonneg fun j _ => (div_pos (rho_pos _ _) (ht j)).le,
      ← ENNReal.ofReal_mul (div_pos (rho_pos _ _) h0).le, ← ENNReal.ofReal_mul (by positivity), prod_div_distrib,
      sub_zero, div_mul_div_comm, h x]
    congr 1
    generalize theta (a * √v) _ = θ at h1 ⊢
    generalize ∏ j, theta (2 ^ 160 * (a / √(μ j))) 0 = T at hT ⊢
    generalize rho _ _ = R
    field_simp
  · obtain ⟨j, hj⟩ := not_forall.mp hg
    refine ⟨0, fun x => ?_⟩
    rw [prod_eq_zero (mem_univ j) (fine_off _ fun h => hj ((onGrid_sub _ x).mp h)), mul_zero, zero_mul]
end Moulin.Engine.Hint
