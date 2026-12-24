import Ml87.Glaze.Groups.Renewal.Statement.Looks
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Algebra.BigOperators.Field
/-! # Linear maps of independent normal values -/
noncomputable section
namespace Glaze.Game.Joined.Renewal
open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal

theorem dual_gauss (v : ℝ≥0) (L : StrongDual ℝ ℝ) : charFunDual (gaussianReal 0 v) L = Complex.exp (-(v * L 1 ^ 2 / 2 : ℝ)) := by
  have e : (L : ℝ → ℝ) = (L 1 * ·) := funext fun x => by rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [charFunDual_eq_charFun_map_one, e, charFun_map_mul, charFun_gaussianReal]
  congr 1; push_cast; ring

/-- The map with the matrix `a, b; c, d`. -/
def mix (a b c d : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ := LinearMap.toContinuousLinearMap
  { toFun y := (a * y.1 + b * y.2, c * y.1 + d * y.2)
    map_add' y z := by ext <;> simp <;> ring
    map_smul' t y := by ext <;> simp <;> ring }
theorem mix_apply (a b c d : ℝ) (y : ℝ × ℝ) : mix a b c d y = (a * y.1 + b * y.2, c * y.1 + d * y.2) := rfl
/-- Two sums of independent normal values are independent if their covariance is zero. -/
theorem map_mix {a b c d u v u' v' : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (e1 : a ^ 2 * u + b ^ 2 * v = u') (e2 : c ^ 2 * u + d ^ 2 * v = v') (e3 : a * c * u + b * d * v = 0) :
    ((normal u).prod (normal v)).map (mix a b c d) = (normal u').prod (normal v') := by
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have lin (x y : ℝ) : L (x, y) = x * L (1, 0) + y * L (0, 1) := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]; simp
  rw [charFunDual_map, charFunDual_prod, charFunDual_prod]
  simp only [dual_gauss, ← Complex.exp_add, coe_toNNReal _ hu, coe_toNNReal _ hv, coe_toNNReal u' (by rw [← e1]; positivity), coe_toNNReal v' (by rw [← e2]; positivity),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, mix_apply, mul_one, mul_zero, add_zero, zero_add]
  rw [lin a c, lin b d]
  congr 1
  norm_cast
  linear_combination (-(L (1, 0)) ^ 2 / 2) * e1 - (L (0, 1)) ^ 2 / 2 * e2 - L (1, 0) * L (0, 1) * e3

theorem first : First := fun ρ p P hρ hp hP e => by
  have k : ρ ^ 2 = 1 / (p + P) := by rw [e]; simp
  refine Eq.trans (congrArg (Measure.map · _) (funext fun y => ?_)) (map_mix (a := 1) (b := ρ ^ 2 * P) (c := 1) (d := ρ ^ 2 * P - 1) (sq_nonneg ρ) (by positivity) ?_ ?_ ?_)
  · rw [mix_apply]; ext <;> simp; ring
  all_goals rw [k]; field_simp; ring

theorem split : Split := fun p P hp h => by
  have d : 0 < P - p := sub_pos.2 h
  have hP : 0 < P := hp.trans h
  refine Eq.trans (congrArg (Measure.map · _) (funext fun y => ?_)) (map_mix (a := 1) (b := -1) (c := 1) (d := p / (P - p)) (by positivity)
    (sub_nonneg.2 (one_div_le_one_div_of_le hp h.le)) (by ring) ?_ ?_)
  · rw [mix_apply]; ext <;> simp <;> ring
  all_goals field_simp; ring

variable {κ : Type} [Fintype κ]
/-- The values `β ν + n - β ⟨β, n⟩/p`. -/
def fill (β V : κ → ℝ) (p : ℝ) : ℝ × (κ → ℝ) →L[ℝ] κ → ℝ := LinearMap.toContinuousLinearMap
  { toFun y k := β k * y.1 + (y.2 k - β k * (∑ l, β l * y.2 l / V l) / p)
    map_add' y z := funext fun x => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, add_div, sum_add_distrib]; ring
    map_smul' c y := funext fun x => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ c, mul_div_assoc, ← mul_sum]; ring }
theorem fill_apply (β V : κ → ℝ) (p : ℝ) (y) (k : κ) : fill β V p y k = β k * y.1 + (y.2 k - β k * (∑ l, β l * y.2 l / V l) / p) := rfl

theorem copies : Copies := fun κ _ β V p hV hp e => by
  classical
  change Measure.map (fill β V p) _ = _
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have lin (v : κ → ℝ) : L v = ∑ x, v x * L (Pi.single x 1) := by
    conv_lhs => rw [← univ_sum_single v, map_sum]
    exact sum_congr rfl fun x _ => by rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  rw [charFunDual_map, charFunDual_prod, charFunDual_pi, charFunDual_pi]
  simp only [dual_gauss, ← Complex.exp_sum, ← Complex.exp_add, coe_toNNReal _ (one_div_pos.2 hp).le, coe_toNNReal _ (hV _).le,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ContinuousLinearMap.single_apply]
  set t : κ → ℝ := fun x => L (Pi.single x 1) with ht
  have e1 : L (fill β V p (1, 0)) = ∑ x, β x * t x := by rw [lin]; simp [fill_apply, ht]
  have e3 (l : κ) : L (fill β V p (0, Pi.single l 1)) = t l - β l / V l / p * ∑ x, β x * t x := by
    rw [lin]
    simp only [fill_apply, mul_zero, zero_add, sub_mul, sum_sub_distrib, mul_sum]
    congr 1
    · rw [sum_eq_single l (fun x _ n => by simp [n]) (by simp)]; simp [ht]
    · refine sum_congr rfl fun x _ => ?_
      rw [sum_eq_single l (fun x _ n => by simp [n]) (by simp)]; simp [ht]; ring
  simp only [e1, e3]
  congr 1
  simp only [← Complex.ofReal_neg, ← Complex.ofReal_sum, ← Complex.ofReal_add]
  congr 1
  generalize hT : ∑ x, β x * t x = T
  have e' (l : κ) : -(V l * (t l - β l / V l / p * T) ^ 2 / 2) = -(V l * t l ^ 2 / 2) + T / p * (β l * t l) - T ^ 2 / (2 * p ^ 2) * (β l ^ 2 / V l) := by
    have := (hV l).ne'; field_simp; ring
  simp only [e', sum_add_distrib, sum_sub_distrib, ← mul_sum, hT, ← e]
  field_simp; ring

end Glaze.Game.Joined.Renewal
