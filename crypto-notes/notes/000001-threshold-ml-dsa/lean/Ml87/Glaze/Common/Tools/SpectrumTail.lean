import Ml87.Glaze.Common.Tools.SpectrumMgf
import Common.Tools.SpectrumCells
-- A copy of a part of `Common.Tools.SpectrumTail` at the constants of ML-DSA-87.
/-! # Moment bounds for mixtures over 128 values -/
namespace Common.Spectrum
open Finset Real Function
open scoped ENNReal

variable {X : Type} {P : PMF X} {s : X → Fin 128 → ℝ} {C : ℝ≥0∞}

theorem gen_nonneg {a b l : ℝ} (h : l * a < 1) : 0 ≤ gen a b l :=
  mul_nonneg (pow_nonneg (inv_nonneg.2 (sub_nonneg.2 h.le)) _) (by positivity)

/-- Products of positive mixtures, one for each value. -/
theorem Mgf.mixed {a b μ : ℝ} (h : Mgf P s a b μ C) {ι : Fin 128 → Type} [∀ j, Fintype (ι j)] (c l : ∀ j, ι j → ℝ)
    (c0 : ∀ j k, 0 ≤ c j k) (hl : ∀ j k, -μ ≤ l j k ∧ l j k * a < 1 ∧ l j k * b < 1) :
    mean P (fun x => .ofReal (∏ j, ∑ k, c j k * exp (l j k * s x j))) ≤ C * .ofReal (∏ j, ∑ k, c j k * gen a b (l j k)) := by
  classical
  have p0 : ∀ κ : ∀ j, ι j, 0 ≤ ∏ j, c j (κ j) := fun κ => prod_nonneg fun j _ => c0 j _
  simp only [Fintype.prod_sum, prod_mul_distrib, ← exp_sum]
  rw [ENNReal.ofReal_sum_of_nonneg fun κ _ => mul_nonneg (p0 κ) (prod_nonneg fun j _ => gen_nonneg (hl j _).2.1), mul_sum]
  simp only [fun x => ENNReal.ofReal_sum_of_nonneg (s := univ) fun (κ : ∀ j, ι j) _ =>
    mul_nonneg (p0 κ) (exp_pos (∑ j, l j (κ j) * s x j)).le]
  rw [mean_sum]
  refine sum_le_sum fun κ _ => ?_
  simp only [ENNReal.ofReal_mul (p0 κ)]
  rw [mean_mul, mul_left_comm]
  exact mul_le_mul_right (h _ fun j => hl j _) _

/-- The mean of a mixture under `a G₇ + b G₈`. -/
def Mix.mass (h : Mix) (a b : ℚ) : ℚ := (h.map fun p => p.1 * ((1 - p.2 * a)⁻¹ ^ 7 * (1 - p.2 * b)⁻¹ ^ 8)).sum
/-- Weights and exponents are in range. -/
def Mix.fits (h : Mix) (a b μ : ℚ) : Bool := h.all fun p => decide (0 ≤ p.1 ∧ -μ ≤ p.2 ∧ p.2 * a < 1 ∧ p.2 * b < 1)

theorem Mix.mass_eq (h : Mix) (a b : ℚ) : (h.mass a b : ℝ) = ∑ k : Fin h.length, h[k.1].1 * gen a b h[k.1].2 := by
  rw [Fin.sum_univ_fun_getElem h fun p => (p.1 : ℝ) * gen a b p.2, Mix.mass, Rat.cast_list_sum, List.map_map]
  congr 2; funext p; simp [gen]
theorem Mix.fits_at {h : Mix} {a b μ : ℚ} (fit : h.fits a b μ = true) (k : Fin h.length) :
    (0 : ℝ) ≤ h[k.1].1 ∧ -(μ : ℝ) ≤ h[k.1].2 ∧ (h[k.1].2 : ℝ) * a < 1 ∧ (h[k.1].2 : ℝ) * b < 1 := by
  exact_mod_cast of_decide_eq_true (List.all_eq_true.1 fit _ (List.getElem_mem k.2))
theorem Mix.mass_nonneg {h : Mix} {a b μ : ℚ} (fit : h.fits a b μ = true) : (0 : ℝ) ≤ h.mass a b := by
  rw [Mix.mass_eq]; exact sum_nonneg fun k _ => mul_nonneg (Mix.fits_at fit k).1 (gen_nonneg (Mix.fits_at fit k).2.2.1)

theorem Mgf.mixes {a b μ : ℚ} (h : Mgf P s a b μ C) (m : Fin 128 → Mix) (fit : ∀ j, (m j).fits a b μ = true) :
    mean P (fun x => .ofReal (∏ j, (m j).at (s x j))) ≤ C * .ofReal (∏ j, ((m j).mass a b : ℝ)) := by
  simp only [Mix.mass_eq, Mix.at, ← Fin.sum_univ_fun_getElem]
  exact h.mixed (fun j (k : Fin (m j).length) => (m j)[k.1].1) (fun j k => (m j)[k.1].2) (fun j k => (Mix.fits_at (fit j) k).1)
    fun j k => (Mix.fits_at (fit j) k).2

/-- One value under the mixture `top`, at any place, and the others under `all`. -/
theorem Mgf.one_apart {a b μ M T : ℚ} (h : Mgf P s a b μ C) {all top : Mix} (f1 : all.fits a b μ = true) (f2 : top.fits a b μ = true)
    (m1 : all.mass a b ≤ M) (m2 : top.mass a b ≤ T) {E : X → Prop}
    (hE : ∀ x ∈ P.support, E x → ∃ i, 1 ≤ ∏ j, (update (fun _ => all) i top j).at (s x j)) :
    mean P (fun x => ind (E x)) ≤ C * .ofReal (128 * T * M ^ 127 : ℚ) := by
  have m0 := Mix.mass_nonneg f1
  have t0 := Mix.mass_nonneg f2
  have m1 : (all.mass a b : ℝ) ≤ M := by exact_mod_cast m1
  have m2 : (top.mass a b : ℝ) ≤ T := by exact_mod_cast m2
  calc mean P (fun x => ind (E x))
      ≤ mean P fun x => ∑ i, .ofReal (∏ j, (update (fun _ => all) i top j).at (s x j)) := mean_mono _ fun x hx => by
        unfold ind; split_ifs with e
        · obtain ⟨i, hi⟩ := hE x hx e
          exact (ENNReal.one_le_ofReal.2 hi).trans (single_le_sum (f := fun i => ENNReal.ofReal
            (∏ j, (update (fun _ => all) i top j).at (s x j))) (fun _ _ => zero_le) (mem_univ i))
        · exact zero_le
    _ ≤ ∑ _i : Fin 128, C * .ofReal (T * M ^ 127) := by
        rw [mean_sum]
        refine sum_le_sum fun i _ => (h.mixes _ fun j => ?_).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
        · rcases eq_or_ne j i with rfl | e
          · rwa [update_self]
          · rwa [update_of_ne e]
        · simp only [apply_update (fun _ (m : Mix) => (m.mass a b : ℝ))]
          rw [prod_update_of_mem (mem_univ i), prod_const, card_sdiff_of_subset (subset_univ _)]
          simp only [card_univ, Fintype.card_fin, card_singleton]
          exact mul_le_mul m2 (pow_le_pow_left₀ m0 m1 _) (by positivity) (t0.trans m2)
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2; push_cast; ring

/-- `τ` times the mean plus `A` times the deviation. -/
noncomputable def stat (τ A : ℝ) (v : Fin 128 → ℝ) : ℝ :=
  τ * ((∑ j, v j) / 128) + A * √((∑ j, (v j - (∑ i, v i) / 128) ^ 2) / 128)

end Common.Spectrum
