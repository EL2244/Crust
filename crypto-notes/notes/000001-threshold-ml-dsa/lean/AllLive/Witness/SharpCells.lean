import AllLive.Witness.SharpTables
import AllLive.Witness.SharpCoef
/-! # The mean of the rule over a normal shift, from the masses of cells -/
noncomputable section
namespace AllLive.Witness
open Classical Finset MeasureTheory ProbabilityTheory MomentMatching
variable {r : Row}

/-- The normal mass of the cell `[k c, (k + 1) c)`. -/
def cellMass (c : ℝ) (k : ℤ) : ℝ := γ1.real (Set.Ico (k * c) ((k + 1) * c))
theorem cellMass_eq {c : ℝ} (hc : 0 < c) (k : ℤ) :
    cellMass c k = c / √(2 * Real.pi) * ∫ x in (k : ℝ)..(k + 1), Real.exp (-(c ^ 2 / 2) * x ^ 2) := by
  have le : (k : ℝ) * c ≤ (k + 1) * c := by nlinarith
  rw [cellMass, ← integral_indicator_one measurableSet_Ico, integral_gaussianReal_eq_integral_smul one_ne_zero]
  have : (fun x => gaussianPDFReal 0 1 x • (Set.Ico (k * c) ((k + 1) * c)).indicator 1 x) =
      (Set.Ico ((k : ℝ) * c) ((k + 1) * c)).indicator fun x => gaussianPDFReal 0 1 x := by
    funext x; by_cases h : x ∈ Set.Ico ((k : ℝ) * c) ((k + 1) * c) <;> simp [h]
  rw [this, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le le,
    mul_comm (k : ℝ), mul_comm (k + 1 : ℝ), ← intervalIntegral.mul_integral_comp_mul_left, div_eq_mul_inv, mul_assoc,
    ← intervalIntegral.integral_const_mul (√(2 * Real.pi))⁻¹]
  congr 2; funext x; simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]; congr 2; ring
theorem cellMass_neg {c : ℝ} (hc : 0 < c) (k : ℤ) : cellMass c (-k - 1) = cellMass c k := by
  rw [cellMass_eq hc, cellMass_eq hc]
  have := intervalIntegral.integral_comp_neg (fun x : ℝ => Real.exp (-(c ^ 2 / 2) * x ^ 2)) (a := k) (b := k + 1)
  simp only [neg_sq] at this
  rw [this]; congr 2 <;> push_cast <;> ring
theorem cellMass_nonneg (c : ℝ) (k : ℤ) : 0 ≤ cellMass c k := measureReal_nonneg
/-- A table of masses bounds the masses of cells from below. -/
theorem massTab_le_cell {S : ℕ} (hS : 0 < S) {lam : ℚ} {c : ℝ} (hc : 0 < c) (e : c ^ 2 / 2 = lam) {t n k : ℕ} (ht : 0 < t)
    (hn : 2 * lam * n ≤ 3 / 5) (hk : k < n) : c / √(2 * Real.pi) * ((massTab S lam t n).getD k 0 / S) ≤ cellMass c k := by
  have l0 : 0 ≤ lam := by have : (0 : ℝ) ≤ lam := e ▸ by positivity
                          exact_mod_cast this
  rw [cellMass_eq hc, e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (by exact_mod_cast hS), mul_comm]
  simpa using massTab_le hS l0 ht hn hk
theorem sqrt_two_pi : 2.50662827463100050241 ≤ √(2 * Real.pi) ∧ √(2 * Real.pi) ≤ 2.50662827463100050243 :=
  ⟨Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_d20]), Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [Real.pi_lt_d20]⟩⟩
/-- The value of the rule on cell `n` of the grid, continued to both sides. -/
def ext (r : Row) (n : ℤ) : ℝ := entry r (min n.toNat (20 * r.m + 1))
theorem W_cell (m0 : 0 < r.m) {n : ℤ} {θ : ℝ} (h1 : ((n : ℝ) - 1) / r.m - 10 ≤ θ) (h2 : θ < (n : ℝ) / r.m - 10) : r.W θ = ext r n := by
  have mp : (0 : ℝ) < r.m := by exact_mod_cast m0
  have key (j : ℕ) : edge r j ≤ θ ↔ (j : ℤ) < n := by
    unfold edge
    constructor
    · intro h
      have : (j : ℝ) / r.m < n / r.m := by linarith
      exact_mod_cast (div_lt_div_iff_of_pos_right mp).1 this
    · intro h
      have : (j : ℝ) ≤ n - 1 := by exact_mod_cast (by omega : (j : ℤ) ≤ n - 1)
      have := div_le_div_of_nonneg_right this mp.le
      linarith
  have l := idx_le r θ
  rw [W_idx, ext]; congr 1
  have a (j : ℕ) (hj : j ≤ 20 * r.m) : (j : ℤ) < n ↔ j < idx r θ := (key j).symm.trans (le_iff_lt_idx hj)
  have b := a (min (idx r θ) (20 * r.m)) (min_le_right ..)
  have c := a (idx r θ - 1) (by omega)
  omega
/-- The mean of the rule at `u + s ξ`. -/
def smoothM (r : Row) (s u : ℝ) : ℝ := ∫ ξ, r.W (u + s * ξ) ∂γ1
theorem integrable_W (s u : ℝ) : Integrable (fun ξ => r.W (u + s * ξ)) γ1 :=
  (integrable_const 1).mono' (measurable_W.comp (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun _ => by rw [Real.norm_of_nonneg (W_mem _).1]; exact (W_mem _).2)
theorem cells_le {f : ℝ → ℝ} (hf : Integrable f γ1) (f0 : ∀ x, 0 ≤ f x) {c : ℝ} (hc : 0 < c) (T : Finset ℤ) (v : ℤ → ℝ)
    (hv : ∀ k ∈ T, ∀ x ∈ Set.Ico (k * c) ((k + 1) * c), f x = v k) : ∑ k ∈ T, v k * cellMass c k ≤ ∫ x, f x ∂γ1 := by
  have d : Set.Pairwise (↑T) (Function.onFun Disjoint fun k : ℤ => Set.Ico (k * c) ((k + 1) * c)) := fun i _ j _ n => by
    refine Set.disjoint_left.2 fun x a b => n ?_
    have h1 : (i : ℝ) < j + 1 := lt_of_mul_lt_mul_right (a.1.trans_lt b.2) hc.le
    have h2 : (j : ℝ) < i + 1 := lt_of_mul_lt_mul_right (b.1.trans_lt a.2) hc.le
    have : i < j + 1 := by exact_mod_cast h1
    have : j < i + 1 := by exact_mod_cast h2
    omega
  calc _ = ∑ k ∈ T, ∫ x in Set.Ico (k * c) ((k + 1) * c), f x ∂γ1 := sum_congr rfl fun k hk => by
        rw [setIntegral_congr_fun measurableSet_Ico (hv k hk), setIntegral_const, smul_eq_mul, mul_comm]; rfl
    _ = ∫ x in ⋃ k ∈ T, Set.Ico (k * c) ((k + 1) * c), f x ∂γ1 :=
        (integral_biUnion_finset T (fun _ _ => measurableSet_Ico) d fun _ _ => hf.integrableOn).symm
    _ ≤ _ := setIntegral_le_integral hf (ae_of_all _ f0)
/-- At a point of the grid the mean lies above the sum over cells, and below it plus the mass that the bounds miss. -/
theorem smooth_encl (m0 : 0 < r.m) {s : ℝ} (hs : 0 < s) (i : ℤ) (T : Finset ℤ) (μ : ℤ → ℝ)
    (hμ : ∀ k ∈ T, μ k ≤ cellMass (1 / (r.m * s)) k) :
    ∑ k ∈ T, ext r (i + k + 1) * μ k ≤ smoothM r s (i / r.m - 10) ∧
      smoothM r s (i / r.m - 10) ≤ ∑ k ∈ T, ext r (i + k + 1) * μ k + (1 - ∑ k ∈ T, μ k) := by
  have mp : (0 : ℝ) < r.m := by exact_mod_cast m0
  have c0 : 0 < 1 / (r.m * s) := by positivity
  have v (k : ℤ) (x : ℝ) (hx : x ∈ Set.Ico (k * (1 / (r.m * s))) ((k + 1) * (1 / (r.m * s)))) : r.W (i / r.m - 10 + s * x) = ext r (i + k + 1) := by
    have a := mul_le_mul_of_nonneg_left hx.1 hs.le
    have b := mul_lt_mul_of_pos_left hx.2 hs
    have e (y : ℝ) : s * (y * (1 / (r.m * s))) = y / r.m := by field_simp
    rw [e] at a b
    refine W_cell m0 ?_ ?_ <;> push_cast
    · rw [add_sub_cancel_right, add_div]; linarith
    · rw [add_assoc, add_div]; linarith
  have x0 (n : ℤ) : 0 ≤ ext r n ∧ ext r n ≤ 1 := entry_mem r _
  constructor
  · exact (sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hμ k hk) (x0 _).1).trans
      (cells_le (integrable_W s _) (fun _ => (W_mem _).1) c0 T _ fun k _ => v k)
  · have := cells_le (f := fun ξ => 1 - r.W (i / r.m - 10 + s * ξ)) ((integrable_const 1).sub (integrable_W s _))
      (fun _ => sub_nonneg.2 (W_mem _).2) c0 T (fun k => 1 - ext r (i + k + 1)) fun k _ x hx => by rw [v k x hx]
    rw [integral_sub (integrable_const 1) (integrable_W s _)] at this
    have l := sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hμ k hk) (sub_nonneg.2 (x0 (i + k + 1)).2)
    simp only [sub_mul, one_mul, sum_sub_distrib, integral_const, probReal_univ, smul_eq_mul] at this l
    unfold smoothM; linarith
end AllLive.Witness
