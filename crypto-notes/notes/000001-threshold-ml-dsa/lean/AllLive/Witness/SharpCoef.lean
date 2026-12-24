import AllLive.Witness.SharpMehler
import AllLive.Witness.FiguresCoarse
/-! # The Hermite coefficients of the ratio, by a recurrence over the jumps of the table -/
noncomputable section
namespace AllLive.Witness
open Classical Finset MeasureTheory ProbabilityTheory Polynomial MomentMatching
open MomentMatching.Proof (integral_Rf asm_Rf_meas asm_Rf_nonneg)
open MomentMatching.Proof.Hermite (Hp Hp_succ He_eq_eval integrable_poly hasDerivAt_pdf integrable_pdf_smul stein_poly)
open scoped ENNReal Nat
variable {r : Row}

/-- The standard normal density. -/
abbrev pdf0 (x : ℝ) : ℝ := gaussianPDFReal 0 1 x
/-- The step at `e`. -/
def stepAt (e θ : ℝ) : ℝ := if e ≤ θ then 1 else 0
theorem W_sum (θ : ℝ) : r.W θ = entry r 0 + ∑ j ∈ range (20 * r.m + 1), jump r j * stepAt (edge r j) θ := by
  have : ∑ j ∈ range (20 * r.m + 1), jump r j * stepAt (edge r j) θ = ∑ j ∈ range (idx r θ), jump r j := by
    rw [← sum_subset (range_mono (idx_le r θ)) fun j hj n => ?_]
    · refine sum_congr rfl fun j hj => ?_
      have := mem_range.1 hj; have := idx_le r θ
      rw [stepAt, if_pos ((le_iff_lt_idx (by omega)).2 (mem_range.1 hj)), mul_one]
    · rw [stepAt, if_neg fun c => n (mem_range.2 ((le_iff_lt_idx (Nat.lt_succ_iff.1 (mem_range.1 hj))).1 c)), mul_zero]
  rw [this, W_idx]; unfold jump; rw [sum_range_sub]; ring
theorem integral_step (e : ℝ) (f : ℝ → ℝ) : ∫ θ, stepAt e θ * f θ ∂γ1 = ∫ θ in Set.Ioi e, pdf0 θ * f θ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  congr 1; funext θ; by_cases c : e ≤ θ <;> simp [stepAt, c, Set.indicator]
theorem integrable_step (e : ℝ) {f : ℝ → ℝ} (hf : Integrable f γ1) : Integrable (fun θ => stepAt e θ * f θ) γ1 :=
  (hf.indicator (measurableSet_Ici (a := e))).congr (ae_of_all _ fun θ => by by_cases c : e ≤ θ <;> simp [stepAt, c, Set.indicator])
/-- Integration by parts on a half line. -/
theorem step_stein (e : ℝ) (P : ℝ[X]) : ∫ θ, stepAt e θ * (X * P - derivative P).eval θ ∂γ1 = pdf0 e * P.eval e := by
  have d (x : ℝ) : HasDerivAt (fun x => -(pdf0 x * P.eval x)) (pdf0 x * (X * P - derivative P).eval x) x :=
    (((hasDerivAt_pdf x).mul (P.hasDerivAt x)).neg).congr_deriv (by simp; ring)
  have i : IntegrableOn (fun x => pdf0 x * (X * P - derivative P).eval x) (Set.Ioi e) := (integrable_pdf_smul (integrable_poly _)).integrableOn
  rw [integral_step, integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => d x) i (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (fun x _ => d x) i (integrable_pdf_smul (integrable_poly P)).neg.integrableOn)]
  simp
/-- `He_k(θ + B)` as a polynomial in `θ`. -/
def shifted (B : ℝ) (k : ℕ) : ℝ[X] := (Hp k).comp (X + C B)
theorem shifted_eval (B : ℝ) (k : ℕ) (θ : ℝ) : (shifted B k).eval θ = He k (θ + B) := by simp [shifted, He_eq_eval]
theorem shifted_succ (B : ℝ) (k : ℕ) : shifted B (k + 1) = C B * shifted B k + (X * shifted B k - derivative (shifted B k)) := by
  simp only [shifted, Hp_succ, sub_comp, mul_comp, X_comp, derivative_comp]; simp; ring
theorem integrable_He (B : ℝ) (k : ℕ) : Integrable (fun θ => He k (θ + B)) γ1 := by
  simpa only [shifted_eval] using integrable_poly (shifted B k)
/-- `I_k = E W(θ) He_k(θ + B)`. -/
def moment (r : Row) (k : ℕ) : ℝ := ∫ θ, r.W θ * He k (θ + r.B) ∂γ1
theorem moment_eq (k : ℕ) : moment r k = entry r 0 * ∫ θ, He k (θ + r.B) ∂γ1 +
    ∑ j ∈ range (20 * r.m + 1), jump r j * ∫ θ, stepAt (edge r j) θ * He k (θ + r.B) ∂γ1 := by
  have i (j : ℕ) := (integrable_step (edge r j) (integrable_He r.B k)).const_mul (jump r j)
  simp only [moment, W_sum, add_mul, sum_mul, mul_assoc]
  rw [integral_add ((integrable_He _ k).const_mul _) (integrable_finsetSum _ fun j _ => i j), integral_finsetSum _ fun j _ => i j]
  simp only [integral_const_mul]
theorem moment_zero : moment r 0 = r.p := by simp [moment, He, Row.p, pr]
theorem moment_succ' (k : ℕ) : moment r (k + 1) =
    r.B * moment r k + ∑ j ∈ range (20 * r.m + 1), jump r j * (pdf0 (edge r j) * He k (edge r j + r.B)) := by
  have a : ∫ θ, He (k + 1) (θ + r.B) ∂γ1 = r.B * ∫ θ, He k (θ + r.B) ∂γ1 := by
    simp only [← shifted_eval, shifted_succ, eval_add, eval_sub]
    rw [integral_add (g := fun θ : ℝ => (X * shifted r.B k : ℝ[X]).eval θ - (derivative (shifted r.B k)).eval θ) (integrable_poly _)
      ((integrable_poly _).sub (integrable_poly _)), integral_sub (integrable_poly _)
      (integrable_poly _), stein_poly, sub_self, add_zero, ← integral_const_mul]; simp
  have b (e : ℝ) : ∫ θ, stepAt e θ * He (k + 1) (θ + r.B) ∂γ1 =
      r.B * ∫ θ, stepAt e θ * He k (θ + r.B) ∂γ1 + pdf0 e * He k (e + r.B) := by
    simp only [← shifted_eval, shifted_succ, eval_add, mul_add]
    rw [integral_add (integrable_step _ (integrable_poly _)) (integrable_step _ (integrable_poly _)), step_stein, ← integral_const_mul]
    congr 2; funext θ; simp; ring
  simp only [moment_eq, a, b, mul_add, sum_add_distrib, mul_sum]
  rw [add_assoc]; congr 1
  · ring
  · congr 1; exact sum_congr rfl fun _ _ => by ring
theorem abs_δf_le (h : Plain r) (u : ℝ) : |δf r.B (rule r) u| ≤ 9 := by
  have p : 0 < r.p := by linarith [h.half]
  have a := Rp_le (hm := h.window) h u
  have b : Rf r.B r.p r.W u ≤ Rf r.B r.p (env r h.window).ψp u :=
    MomentMatching.Proof.asm_Rf_mono p (fun x => ((env r h.window).le x x (by simp [εθ_pos.le])).2) u
  have c : 0 ≤ Rf r.B r.p r.W u := asm_Rf_nonneg p (fun x => (W_mem x).1) u
  change |Rf r.B r.p r.W u - 1| ≤ 9
  rw [abs_le]; constructor <;> linarith
theorem memLp_δf (h : Plain r) : MemLp (δf r.B (rule r)) 2 γ1 :=
  MemLp.of_bound measurable_δf.aestronglyMeasurable 9 (ae_of_all _ (abs_δf_le h))
theorem coefH_δf (h : Plain r) (k : ℕ) : coefH (δf r.B (rule r)) k = if k = 0 then 0 else moment r k / (r.p * √(k ! : ℝ)) := by
  have p : 0 < r.p := by linarith [h.half]
  have i1 : Integrable (MomentMatching.h k) γ1 := (memLp_h k).integrable (by norm_num)
  have i2 := intMul (memLp_δf h) (memLp_h k)
  have e (u : ℝ) : δf r.B (rule r) u * MomentMatching.h k u =
      Rf r.B r.p (fun θ => r.W θ * He k (θ + r.B) / √(k ! : ℝ)) u - MomentMatching.h k u := by
    change (Rf r.B r.p r.W u - 1) * _ = _
    simp only [Rf, MomentMatching.h, sub_add_cancel]; ring
  have i3 : Integrable (Rf r.B r.p fun θ => r.W θ * He k (θ + r.B) / √(k ! : ℝ)) γ1 :=
    (i2.add i1).congr (ae_of_all _ fun u => by simp [e])
  have o := ortho k 0
  simp only [show ∀ x, MomentMatching.h 0 x = 1 from fun x => by simp [MomentMatching.h, He], mul_one] at o
  rw [coefH]; simp only [e]
  rw [integral_sub i3 i1, integral_Rf, integral_div, o]
  change moment r k / _ / _ - _ = _
  split_ifs with z
  · subst z; rw [moment_zero]; simp [p.ne']
  · rw [sub_zero, div_div, mul_comm]
end AllLive.Witness
