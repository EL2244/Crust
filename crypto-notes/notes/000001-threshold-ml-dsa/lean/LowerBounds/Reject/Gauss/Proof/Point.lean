import LowerBounds.Reject.Gauss.Statement
/-! # Two inequalities on square roots of densities

`sqrt_mix`: averaging the true density and the simulation over the other parties' states keeps the triangle
inequality between their square roots and the error's. `point`: at one response, the mean density over key parts is
bounded by its mean under a weight, plus a multiple of the error. -/
noncomputable section
namespace LowerBounds.Reject.Gauss
open MeasureTheory Real
open scoped ENNReal NNReal

theorem hell_comm (a b : ℝ) : hell a b = hell b a := by unfold hell; ring

theorem measurable_hell {X : Type*} [MeasurableSpace X] {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => ENNReal.ofReal (hell (f x) (g x)) := by
  unfold hell; fun_prop

theorem ofReal_sqrt_sq (a : ℝ) : ENNReal.ofReal (√a) ^ (2 : ℝ) = ENNReal.ofReal a := by
  rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (sqrt_nonneg a), sq_sqrt', ENNReal.ofReal_max]; simp

/-- Minkowski's inequality for the square roots of two densities, averaged over `x`. -/
theorem sqrt_mix {X : Type*} [MeasurableSpace X] (μ : Measure X) {f g : X → ℝ} (hf : Measurable f)
    (hg : Measurable g) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ^ (1 / 2 : ℝ) ≤ (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ^ (1 / 2 : ℝ) +
      (∫⁻ x, ENNReal.ofReal (hell (f x) (g x)) ∂μ) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_Lp_add_le (μ := μ) (p := 2) (f := fun x => ENNReal.ofReal √(g x))
    (g := fun x => ENNReal.ofReal √(hell (f x) (g x))) (by fun_prop)
    (by unfold hell; fun_prop) one_le_two
  simp only [ofReal_sqrt_sq, Pi.add_apply] at h
  refine le_trans (ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by norm_num)) h
  rw [← ofReal_sqrt_sq (f x), ← ENNReal.ofReal_add (sqrt_nonneg _) (sqrt_nonneg _)]
  refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by norm_num)
  rw [hell, sqrt_sq_eq_abs]
  linarith [le_abs_self (√(f x) - √(g x))]

theorem add_sq_le_eta {η : ℝ} (hη : 0 < η) (a b : ℝ≥0∞) :
    (a + b) ^ (2 : ℝ) ≤ ENNReal.ofReal (1 + η) * a ^ (2 : ℝ) + ENNReal.ofReal (1 + 1 / η) * b ^ (2 : ℝ) := by
  have h1 : ENNReal.ofReal (1 + η) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have h2 : ENNReal.ofReal (1 + 1 / η) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rcases eq_or_ne a ∞ with rfl | ha
  · rw [ENNReal.top_rpow_of_pos (y := 2) two_pos, ENNReal.mul_top h1, top_add]; exact le_top
  rcases eq_or_ne b ∞ with rfl | hb
  · rw [ENNReal.top_rpow_of_pos (y := 2) two_pos, ENNReal.mul_top h2]; simp
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb]
  have ha0 := a.toReal_nonneg
  have hb0 := b.toReal_nonneg
  generalize a.toReal = x at *
  generalize b.toReal = y at *
  simp only [ENNReal.rpow_two]
  rw [← ENNReal.ofReal_add ha0 hb0, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow ha0,
    ← ENNReal.ofReal_pow hb0, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (1 + η) * x ^ 2 + (1 + 1 / η) * y ^ 2 - (x + y) ^ 2 = (η * x - y) ^ 2 / η := by field_simp; ring
  have h3 : 0 ≤ (η * x - y) ^ 2 / η := by positivity
  linarith

theorem rpow_half_sq (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := by
  rw [← ENNReal.rpow_mul]; norm_num

/-- The step at one response. `F u` is the density on a pass under the key part `u`, `G` the simulation's and `e u`
the error. A weight `W` of mean 1 and mean square at most `S²` moves the mean of `√F` by at most `S` times the root
of the mean error. -/
theorem point {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {F e W : Ω → ℝ≥0∞}
    (hF : Measurable F) (he : Measurable e) (hW : Measurable W) (G : ℝ≥0∞) {S η : ℝ} (hS : 0 ≤ S) (hη : 0 < η)
    (hW1 : ∫⁻ u, W u ∂P = 1) (hW2 : ∫⁻ u, W u ^ 2 ∂P ≤ ENNReal.ofReal (S ^ 2))
    (h1 : ∀ u, F u ^ (1 / 2 : ℝ) ≤ G ^ (1 / 2 : ℝ) + e u ^ (1 / 2 : ℝ))
    (h2 : ∀ u, G ^ (1 / 2 : ℝ) ≤ F u ^ (1 / 2 : ℝ) + e u ^ (1 / 2 : ℝ)) :
    ∫⁻ u, F u ∂P ≤ ENNReal.ofReal (1 + η) * (∫⁻ u, W u * F u ^ (1 / 2 : ℝ) ∂P) ^ (2 : ℝ) +
      ENNReal.ofReal ((1 + 1 / η) * (1 + S) ^ 2) * ∫⁻ u, e u ∂P := by
  set A := ∫⁻ u, W u * F u ^ (1 / 2 : ℝ) ∂P
  set E := (∫⁻ u, e u ∂P) ^ (1 / 2 : ℝ) with hE
  have hold : ∫⁻ u, W u * e u ^ (1 / 2 : ℝ) ∂P ≤ ENNReal.ofReal S * E := by
    have := ENNReal.lintegral_mul_le_Lp_mul_Lq P (p := 2) (q := 2) Real.HolderConjugate.two_two
      (f := W) (g := fun u => e u ^ (1 / 2 : ℝ)) hW.aemeasurable (by fun_prop)
    simp only [Pi.mul_apply, rpow_half_sq] at this
    refine this.trans (mul_le_mul_left ?_ _)
    simp only [ENNReal.rpow_two]
    refine (ENNReal.rpow_le_rpow hW2 (by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_pow hS, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
  have hG : G ^ (1 / 2 : ℝ) ≤ A + ENNReal.ofReal S * E := by
    calc G ^ (1 / 2 : ℝ) = ∫⁻ u, W u * G ^ (1 / 2 : ℝ) ∂P := by rw [lintegral_mul_const _ hW, hW1, one_mul]
      _ ≤ ∫⁻ u, W u * F u ^ (1 / 2 : ℝ) + W u * e u ^ (1 / 2 : ℝ) ∂P :=
        lintegral_mono fun u => by rw [← mul_add]; exact mul_le_mul_right (h2 u) _
      _ = A + ∫⁻ u, W u * e u ^ (1 / 2 : ℝ) ∂P := lintegral_add_left (by fun_prop) _
      _ ≤ _ := add_le_add_right hold _
  have hM := ENNReal.lintegral_Lp_add_le (μ := P) (p := 2) (f := fun _ => G ^ (1 / 2 : ℝ))
    (g := fun u => e u ^ (1 / 2 : ℝ)) (by fun_prop) (by fun_prop) one_le_two
  simp only [Pi.add_apply, rpow_half_sq, lintegral_const, measure_univ, mul_one] at hM
  have hroot : (∫⁻ u, F u ∂P) ^ (1 / 2 : ℝ) ≤ A + ENNReal.ofReal (1 + S) * E := by
    calc (∫⁻ u, F u ∂P) ^ (1 / 2 : ℝ) ≤ G ^ (1 / 2 : ℝ) + E := by
          refine le_trans (ENNReal.rpow_le_rpow (lintegral_mono fun u => ?_) (by norm_num)) hM
          rw [← rpow_half_sq (F u)]; exact ENNReal.rpow_le_rpow (h1 u) (by norm_num)
      _ ≤ A + ENNReal.ofReal S * E + E := add_le_add_left hG _
      _ = _ := by rw [ENNReal.ofReal_add zero_le_one hS, ENNReal.ofReal_one]; ring
  rw [← rpow_half_sq (∫⁻ u, F u ∂P)]
  refine (ENNReal.rpow_le_rpow hroot (by norm_num)).trans ((add_sq_le_eta hη _ _).trans (le_of_eq ?_))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hE, rpow_half_sq, ENNReal.rpow_two (ENNReal.ofReal (1 + S)),
    ← ENNReal.ofReal_pow (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

end LowerBounds.Reject.Gauss
