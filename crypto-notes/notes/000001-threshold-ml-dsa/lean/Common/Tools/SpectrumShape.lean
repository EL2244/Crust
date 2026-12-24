import Common.Tools.SpectrumRound
import Common.Tools.SpectrumTail
/-! # An integer element above a target, with a bound on the mean and the deviation of its square

The target is lifted by 25.3 units and its coefficients are rounded so that no value falls by more than the lift. One more linear
form, the slope of the statistic against the errors, is kept small by the same rounding. -/
noncomputable section
namespace Common.Spectrum
open Finset Real

section
variable {R : Type} [Field R]
/-- The tangent of the square root at `s²`. -/
def tangent (s x : R) : R := (x / s + s) / 2
/-- The quadratic bound on the statistic, read at the square of `y`. -/
def quart (w A c d y : R) : R := w * y ^ 2 + A / (2 * d) * ((y ^ 2 - c) ^ 2 + d ^ 2)
/-- Its slope. -/
def slope (w A c d y : R) : R := y * (2 * w + 4 * (A / (2 * d)) * (y ^ 2 - c))
end

/-- The target: the tangent at `s²` up to that point, and the square root beyond. -/
def target (s g : ℝ) : ℝ := tangent (max s √g) g

theorem sqrt_le_tangent {s g : ℝ} (hs : 0 < s) (hg : 0 ≤ g) : √g ≤ tangent s g := by
  have e : tangent s g - √g = (√g - s) ^ 2 / (2 * s) := by
    unfold tangent; field_simp; nlinarith [sq_sqrt hg]
  have : 0 ≤ (√g - s) ^ 2 / (2 * s) := by positivity
  linarith
theorem sqrt_le_target {s g : ℝ} (hs : 0 < s) (hg : 0 ≤ g) : √g ≤ target s g := sqrt_le_tangent (lt_max_of_lt_left hs) hg
theorem half_le_target {s g : ℝ} (hs : 0 < s) (hg : 0 ≤ g) : s / 2 ≤ target s g := by
  have h : 0 < max s √g := lt_max_of_lt_left hs
  have := div_nonneg hg h.le
  have := le_max_left s √g
  unfold target tangent; linarith
theorem target_of_le {s g : ℝ} (hs : 0 < s) (h : g ≤ s ^ 2) : target s g = tangent s g := by
  rw [target, max_eq_left (sqrt_le_iff.2 ⟨hs.le, h⟩)]
theorem target_sq {s r : ℝ} (hr : 0 ≤ r) : target s (r ^ 2) = tangent (max s r) (r ^ 2) := by rw [target, sqrt_sq hr]
theorem target_le_tangent {s s' g : ℝ} (hs : 0 < s) (hs' : s ≤ s') (hg : 0 ≤ g) : target s g ≤ tangent s' g := by
  have p : 0 < s' := hs.trans_le hs'
  rcases le_total √g s with h | h
  · have hg' : g ≤ s * s' := by nlinarith [sq_sqrt hg, sqrt_nonneg g]
    have e : tangent s' g - tangent s g = (s' - s) * (s * s' - g) / (2 * s * s') := by unfold tangent; field_simp; ring
    have : 0 ≤ (s' - s) * (s * s' - g) / (2 * s * s') := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    rw [target, max_eq_left h]; linarith
  · have q : 0 < √g := hs.trans_le h
    rw [target, max_eq_right h, show tangent √g g = √g by unfold tangent; rw [div_sqrt]; ring]
    exact sqrt_le_tangent p hg
theorem tangent_mean (s x₀ x₁ u : ℝ) : tangent s ((1 - u) * x₀ + u * x₁) = (1 - u) * tangent s x₀ + u * tangent s x₁ := by
  unfold tangent; ring
/-- The target is concave. -/
theorem mean_le_target {s x₀ x₁ u : ℝ} (hs : 0 < s) (h0 : 0 ≤ x₀) (h1 : 0 ≤ x₁) (u0 : 0 ≤ u) (u1 : u ≤ 1) :
    (1 - u) * target s x₀ + u * target s x₁ ≤ target s ((1 - u) * x₀ + u * x₁) := by
  rw [show target s ((1 - u) * x₀ + u * x₁) = tangent _ _ from rfl, tangent_mean]
  exact add_le_add (mul_le_mul_of_nonneg_left (target_le_tangent hs (le_max_left _ _) h0) (by linarith))
    (mul_le_mul_of_nonneg_left (target_le_tangent hs (le_max_left _ _) h1) u0)

/-- The deviation is at most a quadratic mean. -/
theorem stat_le {w A c d : ℝ} (hA : 0 ≤ A) (hd : 0 < d) (v : Fin 128 → ℝ) :
    stat w A v ≤ (∑ j, (w * v j + A / (2 * d) * ((v j - c) ^ 2 + d ^ 2))) / 128 := by
  set m := (∑ j, v j) / 128 with hm
  set V := (∑ j, (v j - m) ^ 2) / 128 with hV
  have V0 : 0 ≤ V := by positivity
  have amgm : √V * (2 * d) ≤ V + d ^ 2 := by nlinarith [sq_nonneg (√V - d), sq_sqrt V0]
  have shift : ∑ j, (v j - c) ^ 2 = 128 * V + 128 * (m - c) ^ 2 := by
    have e : ∀ j, (v j - c) ^ 2 = (v j - m) ^ 2 + 2 * (m - c) * v j + (c ^ 2 - m ^ 2) := fun j => by ring
    simp only [e, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hV, show ∑ j, v j = 128 * m by rw [hm]; ring]; push_cast; ring
  have k3 : A * √V ≤ A / (2 * d) * (V + (m - c) ^ 2 + d ^ 2) :=
    (show A * √V = A / (2 * d) * (√V * (2 * d)) by field_simp).trans_le
      (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (m - c)]) (by positivity))
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, shift]
  rw [show ∑ j, v j = 128 * m by rw [hm]; ring]
  change w * m + A * √V ≤ _
  push_cast
  linarith
theorem stat_mul {w A k : ℝ} (hk : 0 ≤ k) (v : Fin 128 → ℝ) : stat w A (fun j => k * v j) = k * stat w A v := by
  have e : ∀ j, (k * v j - k * (∑ i, v i) / 128) ^ 2 = k ^ 2 * (v j - (∑ i, v i) / 128) ^ 2 := fun j => by ring
  simp only [stat, ← mul_sum, e]
  rw [mul_div_assoc (k ^ 2), sqrt_mul (sq_nonneg k), sqrt_sq hk]
  ring

theorem hoeffding_sum : 128 * exp (-(2 * 25.3 ^ 2 / 255)) + exp (-1.87) < 1 := by
  have up : ∀ (x y : ℚ), unit ≤ y * expLo x → 0 < y → exp (-(x : ℝ)) ≤ y := fun x y h hy => by
    have h1 : (unit : ℝ) ≤ y * expLo x := by exact_mod_cast h
    have h2 := mul_le_mul_of_nonneg_left (expLo_le x) (show (0 : ℝ) ≤ y by exact_mod_cast hy.le)
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have := unit_pos
    nlinarith
  have h1 := up (2 * 25.3 ^ 2 / 255) 0.006603 (by decide +kernel) (by norm_num)
  have h2 := up 1.87 0.15413 (by decide +kernel) (by norm_num)
  norm_num at h1 h2 ⊢
  linarith

/-- The forms that a rounding keeps small: the slope `s` against the errors, and the fall of each value. -/
def forms (β U : ℝ) (s : Fin 128 → ℝ) (i : Option (Fin 128)) (t : Fin 128) : ℝ :=
  i.elim (4 * β * U * (twice t * coef s t)) fun j => -(4 * 25.3 / 255) * (twice t * cs t j)
/-- Their levels. -/
def marks (β U : ℝ) (s : Fin 128 → ℝ) (i : Option (Fin 128)) : ℝ := i.elim (1.87 + ∑ t, forms β U s none t ^ 2 / 8) fun _ => 4 * 25.3 ^ 2 / 255
theorem forms_sum (β U : ℝ) (s : Fin 128 → ℝ) : ∑ i, exp (∑ t, forms β U s i t ^ 2 / 8 - marks β U s i) < 1 := by
  rw [Fintype.sum_option]
  have : ∀ j, ∑ t, forms β U s (some j) t ^ 2 / 8 - 4 * 25.3 ^ 2 / 255 = -(2 * 25.3 ^ 2 / 255) := fun j => by
    simp only [forms, Option.elim, mul_pow _ (twice _ * _), ← sum_div, ← mul_sum, sum_twice_cs_sq]; ring
  simp only [marks, Option.elim, this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sub_add_cancel_right]
  have := hoeffding_sum
  push_cast; linarith
/-- `z` rounds the coefficients of `U y` and keeps the forms below their levels. -/
def Rounds (β U : ℝ) (y s : Fin 128 → ℝ) (z : Fin 128 → ℤ) : Prop := (∀ t, ⌊U * coef y t⌋ ≤ z t ∧ z t ≤ ⌈U * coef y t⌉) ∧
  ∀ i, ∑ t, forms β U s i t * (z t - U * coef y t) ≤ marks β U s i
theorem exists_rounds (β U : ℝ) (y s : Fin 128 → ℝ) : ∃ z, Rounds β U y s z := exists_round _ _ _ (forms_sum β U s)

/-- **The element.** The targets are `τ j` on the unit `U`. If their coefficients fit three digits, such a rounding has short
coefficients and lies above them, and its statistic is at most the lifted mean plus two small terms. -/
theorem Rounds.above {w A c d β U Y M : ℝ} (hA : 0 ≤ A) (hd : 0 < d) (hβ : 0 < β) (hU : 0 < U) (τ : Fin 128 → ℝ) (τ0 : ∀ j, 0 ≤ τ j)
    (top : ∀ j, τ j + 25.3 / U ≤ Y) (M0 : 0 ≤ M) (hM : w + A / (2 * d) * (6 * (Y + 255 / U) ^ 2 - 2 * c) ≤ M)
    (short : ∀ t, t ≠ 0 → |U * coef τ t| ≤ 364) {z : Fin 128 → ℤ}
    (hr : Rounds β U (fun j => τ j + 25.3 / U) (fun j => slope w A c d (τ j + 25.3 / U)) z) : (∀ t, t ≠ 0 → |z t| ≤ 364) ∧
      (∀ j, U * τ j ≤ vals (fun t => z t) j) ∧ stat w A (fun j => vals (fun t => z t) j ^ 2) ≤ U ^ 2 *
        ((∑ j, (quart w A c d (τ j + 25.3 / U) + β * slope w A c d (τ j + 25.3 / U) ^ 2)) / 128 + 1.87 / (4 * β * U ^ 2) +
          255 * M / U ^ 2) := by
  set y : Fin 128 → ℝ := fun j => τ j + 25.3 / U with hy
  set s : Fin 128 → ℝ := fun j => slope w A c d (y j) with hs
  obtain ⟨hz, h⟩ := hr
  set b := forms β U s
  set ε : Fin 128 → ℝ := fun t => z t - U * coef y t with hε
  have ε1 : ∀ t, |ε t| ≤ 1 := fun t => by
    have h1 : ((⌊U * coef y t⌋ : ℤ) : ℝ) ≤ z t := by exact_mod_cast (hz t).1
    have h2 : (z t : ℝ) ≤ (⌈U * coef y t⌉ : ℤ) := by exact_mod_cast (hz t).2
    exact abs_le.2 ⟨by linarith [Int.lt_floor_add_one (U * coef y t)], by linarith [Int.ceil_lt_add_one (U * coef y t)]⟩
  have tw : ∀ t, 0 ≤ twice t := fun t => by unfold twice; split_ifs <;> norm_num
  have tws : ∑ t, twice t = 255 := by
    rw [Fin.sum_univ_succ]; simp [twice, Fin.succ_ne_zero]; norm_num
  have val : ∀ j, vals (fun t => z t) j = U * (y j + vals ε j / U) := fun j => by
    have := congrFun (vals_coef y) j
    rw [mul_add, mul_div_cancel₀ _ hU.ne', ← this]
    simp only [vals, mul_sum, ← sum_add_distrib, ε]
    exact sum_congr rfl fun t _ => by ring
  have low : ∀ j, -25.3 ≤ vals ε j := fun j => by
    have := h (some j)
    simp only [b, forms, marks, Option.elim, mul_assoc, ← mul_sum] at this
    simp only [vals, mul_assoc, mul_comm (ε _), ε]
    linarith
  have size : ∀ j, |vals ε j| ≤ 255 := fun j => (abs_sum_le_sum_abs _ _).trans (tws ▸ sum_le_sum fun t _ => by
    rw [abs_mul, abs_mul, abs_of_nonneg (tw t), mul_assoc]
    exact mul_le_of_le_one_right (tw t) (mul_le_one₀ (ε1 t) (abs_nonneg _) (abs_cs_le t j)))
  have sq : (∑ j, vals ε j ^ 2) / 128 ≤ 255 := by
    rw [mean_vals_sq, ← tws]
    exact sum_le_sum fun t _ => mul_le_of_le_one_right (tw t) ((sq_le_one_iff_abs_le_one _).2 (ε1 t))
  have lin : (∑ j, s j * vals ε j) / 128 / U ≤ 1.87 / (4 * β * U ^ 2) + β * ((∑ j, s j ^ 2) / 128) := by
    have h1 := h none
    have h2 : ∑ t, b none t ^ 2 / 8 ≤ (4 * β * U) ^ 2 / 4 * ((∑ j, s j ^ 2) / 128) := by
      rw [← sum_coef_sq, mul_sum]
      refine sum_le_sum fun t _ => ?_
      have : twice t ^ 2 ≤ 2 * twice t := by unfold twice; split_ifs <;> norm_num
      simp only [b, forms, Option.elim, mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ (4 ^ 2 * β ^ 2 * U ^ 2) * coef s t ^ 2)]
    change _ ≤ 1.87 + ∑ t, b none t ^ 2 / 8 at h1
    have h3 : ∑ t, b none t * (z t - U * coef y t) = 4 * β * U * ((∑ j, s j * vals ε j) / 128) := by
      rw [mean_mul_vals, mul_sum]; exact sum_congr rfl fun t _ => by simp only [b, forms, Option.elim, ε]; ring
    rw [h3] at h1
    rw [div_le_iff₀ hU, ← mul_le_mul_iff_right₀ (show 0 < 4 * β * U by positivity)]
    refine (h1.trans (add_le_add le_rfl h2)).trans_eq ?_
    field_simp
  refine ⟨fun t ht => ?_, fun j => ?_, ?_⟩
  · have e : coef y t = coef τ t := by simp only [coef, y, add_mul, sum_add_distrib, ← mul_sum, (sum_cs ht).1, mul_zero, add_zero]
    obtain ⟨h1, h2⟩ := abs_le.1 (short t ht)
    have := hz t
    rw [e] at this
    exact abs_le.2 ⟨le_trans (Int.le_floor.2 (by exact_mod_cast h1)) this.1, this.2.trans (Int.ceil_le.2 (by exact_mod_cast h2))⟩
  · rw [val, mul_add, mul_add, mul_div_cancel₀ _ hU.ne', mul_div_cancel₀ _ hU.ne']; linarith [low j]
  · simp only [val, mul_pow]
    rw [stat_mul (sq_nonneg U)]
    refine mul_le_mul_of_nonneg_left ((stat_le (c := c) hA hd _).trans ?_) (sq_nonneg U)
    have step : ∀ j, w * (y j + vals ε j / U) ^ 2 + A / (2 * d) * (((y j + vals ε j / U) ^ 2 - c) ^ 2 + d ^ 2) ≤
        quart w A c d (y j) + s j * vals ε j / U + M / U ^ 2 * vals ε j ^ 2 := fun j => by
      have y0 : 0 ≤ y j := add_nonneg (τ0 j) (by positivity)
      have e1 : |vals ε j / U| ≤ 255 / U := by rw [abs_div, abs_of_pos hU]; exact div_le_div_of_nonneg_right (size j) hU.le
      rw [mul_div_assoc, show M / U ^ 2 * vals ε j ^ 2 = M * (vals ε j / U) ^ 2 by ring]
      have yt : y j ≤ Y := top j
      simp only [s]
      generalize vals ε j / U = e at e1
      generalize y j = x at y0 yt
      obtain ⟨e2, e3⟩ := abs_le.1 e1
      have k0 : 0 ≤ A / (2 * d) := by positivity
      have h4 : 6 * x ^ 2 + 4 * x * e + e ^ 2 ≤ 6 * (Y + 255 / U) ^ 2 := by nlinarith
      have h5 := mul_le_mul_of_nonneg_left ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (sub_le_sub_right h4 (2 * c)) k0)).trans hM) (sq_nonneg e)
      unfold quart slope
      nlinarith
    refine (div_le_div_of_nonneg_right (sum_le_sum fun j _ => step j) (by norm_num)).trans ?_
    simp only [sum_add_distrib, ← mul_sum, ← sum_div]
    have := mul_le_mul_of_nonneg_left sq (show 0 ≤ M / U ^ 2 by positivity)
    have e : (∑ j, s j * vals ε j) / 128 / U = (∑ j, s j * vals ε j) / U / 128 := by ring
    have e' : 255 * M / U ^ 2 = M / U ^ 2 * 255 := by ring
    change _ ≤ (∑ j, quart w A c d (y j) + β * ∑ j, s j ^ 2) / 128 + _ + _
    linarith
end Common.Spectrum
