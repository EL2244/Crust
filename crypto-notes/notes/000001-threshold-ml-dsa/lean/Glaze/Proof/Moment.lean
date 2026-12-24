import Glaze.Statement.Chain
import Common.Tools.Mean
/-! # Glaze: the moment of one release

One bound at each point, from `log x ≤ x - 1` and the first terms of the exponential series, gives the moment over a
measure and over a distribution on any type. -/
noncomputable section
namespace Glaze.Proof
open Common MeasureTheory Real
open scoped ENNReal

lemma exp_le_quadratic {t : ℝ} (h : |t| ≤ 1 / 1000) : exp t ≤ 1 + t + 0.501 * t ^ 2 := by
  have b := Real.exp_bound (x := t) (h.trans (by norm_num)) (n := 3) (by norm_num)
  have e : ∑ m ∈ Finset.range 3, t ^ m / (m.factorial : ℝ) = 1 + t + t ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [e] at b
  have b' := (abs_le.1 b).2
  have c : |t| ^ 3 ≤ 1 / 1000 * t ^ 2 := by
    rw [pow_succ', sq_abs]; exact mul_le_mul_of_nonneg_right h (sq_nonneg t)
  norm_num [Nat.factorial] at b'
  nlinarith [sq_nonneg t]

lemma point {α x τ : ℝ} (hα : 2 ≤ α) (hx : α * |x - 1| ≤ 1 / 1000) (τ0 : 0 ≤ τ) (hτ : α * τ ≤ 1 / 100) :
    (x * (1 + τ)) ^ α ≤ 1 + α * (x - 1) + 0.501 * α ^ 2 * (x - 1) ^ 2 + 1.03 * α * τ := by
  have a0 : 0 ≤ α := by linarith
  have x1 : |x - 1| ≤ 1 / 2 := by nlinarith [abs_nonneg (x - 1)]
  have x0 : 0 < x := by have := (abs_le.1 x1).1; linarith
  have t0 : 0 < 1 + τ := by linarith
  have ht : |α * (x - 1)| ≤ 1 / 1000 := by rwa [abs_mul, abs_of_nonneg a0]
  have l : log (x * (1 + τ)) ≤ (x - 1) + τ := by
    rw [log_mul x0.ne' t0.ne']
    have := log_le_sub_one_of_pos x0
    have := log_le_sub_one_of_pos t0
    linarith
  have s0 : 0 ≤ α * τ := mul_nonneg a0 τ0
  have h1 : (x * (1 + τ)) ^ α ≤ exp (α * (x - 1)) * exp (α * τ) := by
    rw [rpow_def_of_pos (mul_pos x0 t0), ← exp_add]
    exact exp_le_exp.2 (by nlinarith)
  have h2 := exp_le_quadratic ht
  have h3 : exp (α * τ) ≤ 1 + 1.01 * (α * τ) := by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := α * τ) (by rw [abs_of_nonneg s0]; linarith))).2
    nlinarith
  have h4 : exp (α * (x - 1)) ≤ 1.01 := by
    have := (abs_le.1 ht).2
    have := (abs_le.1 ht).1
    nlinarith
  have h5 : exp (α * (x - 1)) * exp (α * τ) ≤ exp (α * (x - 1)) + 1.01 * (1.01 * (α * τ)) := by
    have e0 := (exp_pos (α * (x - 1))).le
    nlinarith [mul_le_mul_of_nonneg_left h3 e0, mul_le_mul_of_nonneg_right h4 (show 0 ≤ 1.01 * (α * τ) by positivity)]
  nlinarith

lemma two_rpow_le {x : ℝ} (n : ℕ) (h : (n : ℝ) ≤ x) : (2 : ℝ) ^ (-x) ≤ (2 : ℝ)⁻¹ ^ n := by
  rw [inv_pow, ← rpow_natCast, ← rpow_neg (by norm_num)]
  exact rpow_le_rpow_of_exponent_le one_le_two (by linarith)

section
variable {α ε : ℝ} {h : ℕ} (a2 : 2 ≤ α) (a28 : α ≤ 2 ^ 28) (e0 : 0 ≤ ε) (e1 : ε ≤ (2 : ℝ) ^ (-40.5 : ℝ)) (h128 : h ≤ 128)
include a2 a28 e0 e1 h128

/-- The bound at one point, in the ranges of the lemma. -/
lemma point' {x τ : ℝ} (hx : |x - 1| ≤ 2.01 * ε) (τ0 : 0 ≤ τ) (hτ : τ ≤ h * (2 : ℝ) ^ (-67.8 : ℝ)) :
    0 ≤ x ∧ (x * (1 + τ)) ^ α ≤ 1 + α * (x - 1) + 0.501 * α ^ 2 * (x - 1) ^ 2 + 1.03 * α * τ := by
  have b1 : ε ≤ (2 : ℝ)⁻¹ ^ 40 := e1.trans (two_rpow_le 40 (by norm_num))
  have b2 : (2 : ℝ) ^ (-67.8 : ℝ) ≤ (2 : ℝ)⁻¹ ^ 67 := two_rpow_le 67 (by norm_num)
  have hh : (h : ℝ) ≤ 128 := by exact_mod_cast h128
  have x1 : |x - 1| ≤ 2.01 * (2 : ℝ)⁻¹ ^ 40 := hx.trans (by linarith)
  have t1 : τ ≤ 128 * (2 : ℝ)⁻¹ ^ 67 := hτ.trans (mul_le_mul hh b2 (by positivity) (by norm_num))
  refine ⟨?_, point a2 ?_ τ0 ?_⟩
  · have := (abs_le.1 x1).1
    have : 2.01 * (2 : ℝ)⁻¹ ^ 40 ≤ 1 := by norm_num
    linarith
  · exact (mul_le_mul a28 x1 (abs_nonneg _) (by positivity)).trans (by norm_num)
  · exact (mul_le_mul a28 t1 τ0 (by positivity)).trans (by norm_num)

omit a28 e0 e1 h128 in
lemma sum_le_exp : 1 + 0.501 * α ^ 2 * (1.001 * ε ^ 2) + 1.03 * α * (2.5 * h * (2 : ℝ)⁻¹ ^ 77) ≤
    exp (α * releasePrice α ε h) := by
  refine le_trans ?_ (add_one_le_exp _)
  unfold releasePrice
  have p1 : 0 ≤ α ^ 2 * ε ^ 2 := by positivity
  have p2 : 0 ≤ α * (h * (2 : ℝ)⁻¹ ^ 77) := by positivity
  nlinarith

/-- The moment over a distribution on any type. -/
lemma moment_mean {β : Type} (p : PMF β) (Ξ τ : β → ℝ) (m1 : mean p (fun a => .ofReal (Ξ a)) = 1)
    (near : ∀ a, |Ξ a - 1| ≤ 2.01 * ε) (m2 : mean p (fun a => .ofReal ((Ξ a - 1) ^ 2)) ≤ .ofReal (1.001 * ε ^ 2))
    (range : ∀ a, 0 ≤ τ a ∧ τ a ≤ h * (2 : ℝ) ^ (-67.8 : ℝ))
    (m3 : mean p (fun a => .ofReal (τ a)) ≤ .ofReal (2.5 * h * (2 : ℝ)⁻¹ ^ 77)) :
    mean p (fun a => ENNReal.ofReal (Ξ a * (1 + τ a)) ^ α) ≤ .ofReal (exp (α * releasePrice α ε h)) := by
  have a0 : 0 ≤ α := by linarith
  have pt : ∀ a, ENNReal.ofReal (Ξ a * (1 + τ a)) ^ α + .ofReal α ≤
      (.ofReal α * .ofReal (Ξ a) + .ofReal (0.501 * α ^ 2) * .ofReal ((Ξ a - 1) ^ 2) +
        .ofReal (1.03 * α) * .ofReal (τ a)) + 1 := fun a => by
    obtain ⟨x0, b⟩ := point' a2 a28 e0 e1 h128 (near a) (range a).1 (range a).2
    have t0 := (range a).1
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) a0, ← ENNReal.ofReal_add (by positivity) a0,
      ← ENNReal.ofReal_mul a0, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have m := mean_mono p fun a _ => pt a
  rw [mean_add_const, mean_add_const, mean_add, mean_add, mean_mul, mean_mul, mean_mul, m1, mul_one] at m
  have m' : mean p (fun a => ENNReal.ofReal (Ξ a * (1 + τ a)) ^ α) + .ofReal α ≤
      (1 + .ofReal (0.501 * α ^ 2) * .ofReal (1.001 * ε ^ 2) +
        .ofReal (1.03 * α) * .ofReal (2.5 * h * (2 : ℝ)⁻¹ ^ 77)) + .ofReal α := by
    refine (m.trans (add_le_add_left (add_le_add (add_le_add_right (mul_le_mul_right m2 _) _)
      (mul_le_mul_right m3 _)) _)).trans (le_of_eq ?_)
    ring
  refine (ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top m').trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (sum_le_exp a2)
end

theorem moment : Moment := by
  intro Y _ Q _ Ξ τ α ε h mΞ mτ a2 a28 e0 e1 h128 ⟨m1, near, m2⟩ range m3
  have bdd : ∀ (f : Y → ℝ) (C : ℝ), Measurable f → (∀ y, |f y| ≤ C) → Integrable f Q := fun f C hf hC =>
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  have i1 : Integrable (fun y => Ξ y - 1) Q := bdd _ _ (by fun_prop) near
  have i2 : Integrable (fun y => (Ξ y - 1) ^ 2) Q := bdd _ ((2.01 * ε) ^ 2) (by fun_prop) fun y => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (near y) 2
  have i3 : Integrable τ Q := bdd _ _ mτ fun y => by rw [abs_of_nonneg (range y).1]; exact (range y).2
  have i0 : Integrable Ξ Q := (i1.add (integrable_const 1)).congr (ae_of_all _ fun y => by simp)
  have z1 : ∫ y, (Ξ y - 1) ∂Q = 0 := by rw [integral_sub i0 (integrable_const _), m1]; simp
  have j1 : Integrable (fun y => 1 + α * (Ξ y - 1)) Q := (integrable_const 1).add (i1.const_mul α)
  have j2 : Integrable (fun y => 1 + α * (Ξ y - 1) + 0.501 * α ^ 2 * (Ξ y - 1) ^ 2) Q := j1.add (i2.const_mul _)
  have a0 : 0 ≤ α := by linarith
  calc ∫ y, (Ξ y * (1 + τ y)) ^ α ∂Q
      ≤ ∫ y, (1 + α * (Ξ y - 1) + 0.501 * α ^ 2 * (Ξ y - 1) ^ 2 + 1.03 * α * τ y) ∂Q := by
        refine integral_mono_of_nonneg (ae_of_all _ fun y => ?_) (j2.add (i3.const_mul _)) (ae_of_all _ fun y => ?_)
        · have := (point' a2 a28 e0 e1 h128 (near y) (range y).1 (range y).2).1
          have := (range y).1
          positivity
        · exact (point' a2 a28 e0 e1 h128 (near y) (range y).1 (range y).2).2
    _ = 1 + 0.501 * α ^ 2 * ∫ y, (Ξ y - 1) ^ 2 ∂Q + 1.03 * α * ∫ y, τ y ∂Q := by
        rw [integral_add j2 (i3.const_mul _), integral_add j1 (i2.const_mul _),
          integral_add (integrable_const 1) (i1.const_mul α), integral_const_mul, integral_const_mul,
          integral_const_mul, z1]
        simp
    _ ≤ 1 + 0.501 * α ^ 2 * (1.001 * ε ^ 2) + 1.03 * α * (2.5 * h * (2 : ℝ)⁻¹ ^ 77) := by gcongr
    _ ≤ _ := sum_le_exp a2

end Glaze.Proof
