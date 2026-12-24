import LowerBounds.Reject.Rests.Proof.Fourth
/-! # A shifted linear image keeps an angle to given directions -/
noncomputable section
namespace LowerBounds.Reject.Rests
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Masked
open scoped ENNReal NNReal InnerProductSpace

namespace Angle
variable {α γ : Type} [Fintype α] [Fintype γ] {k : ℕ}

/-- What is left of a vector off orthonormal directions. -/
def off (e : Fin k → Euc γ) : Euc γ →L[ℝ] Euc γ := ContinuousLinearMap.id ℝ _ - ∑ i, (innerSL ℝ (e i)).smulRight (e i)

theorem norm_off {e : Fin k → Euc γ} (he : Orthonormal ℝ e) (x : Euc γ) : ‖off e x‖ ^ 2 = ‖x‖ ^ 2 - ∑ i, ⟪e i, x⟫_ℝ ^ 2 := by
  have h : off e x = x - ∑ i, ⟪e i, x⟫_ℝ • e i := by simp [off]
  rw [h, norm_sub_sq_real, ← real_inner_self_eq_norm_sq (∑ i, _), he.inner_sum, inner_sum]
  simp only [real_inner_smul_right, conj_trivial, real_inner_comm x, ← sq]
  ring

theorem numbers {A A' q μ : ℝ} (hA : 0 ≤ A) (h : A ≤ A') (hμ : 0 < μ) :
    (A' - A) / A' ≤ 1 - 2 * q * A + q ^ 2 * (μ * A ^ 2 + A' ^ 2 / μ) / 2 := by
  have h1 : A * A' ≤ (μ * A ^ 2 + A' ^ 2 / μ) / 2 := by
    have : (μ * A ^ 2 + A' ^ 2 / μ) / 2 - A * A' = (μ * A - A') ^ 2 / (2 * μ) := by field_simp; ring
    linarith [show 0 ≤ (μ * A - A') ^ 2 / (2 * μ) by positivity]
  have h2 : (A' - A) / A' ≤ 1 - 2 * q * A + q ^ 2 * (A * A') := by
    rcases (hA.trans h).eq_or_lt with h0 | h0
    · rw [← h0, le_antisymm (h0 ▸ h) hA]; simp
    · have : 1 - 2 * q * A + q ^ 2 * (A * A') - (A' - A) / A' = A * (q * A' - 1) ^ 2 / A' := by field_simp; ring
      linarith [show 0 ≤ A * (q * A' - 1) ^ 2 / A' by positivity]
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg q)]

theorem unit (L : Euc α →L[ℝ] Euc γ) (d : Euc γ) {e : Fin k → Euc γ} (he : Orthonormal ℝ e) {l r : ℝ}
    (hl : ∀ x, ‖L x‖ ^ 2 ≤ l * ‖x‖ ^ 2) (hl0 : 0 ≤ l) (hk : k * l < frob L) (hd : ‖d‖ ^ 2 ≤ r * frob L) :
    Integrable (fun y => ∑ i, ⟪e i, d + L y⟫_ℝ ^ 2 / ‖d + L y‖ ^ 2) (normal α) ∧
      ∫ y, ∑ i, ⟪e i, d + L y⟫_ℝ ^ 2 / ‖d + L y‖ ^ 2 ∂normal α ≤
        1 - (frob L - k * l) ^ 2 / ((frob L - k * l + 2 * l) * ((1 + r) * frob L)) := by
  have short : ∀ x, ‖off e x‖ ^ 2 ≤ ‖x‖ ^ 2 := fun x => by
    rw [norm_off he]; exact sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨a1, a2, a3⟩ := fourth_holds α γ L d l hl0 hl
  obtain ⟨b1, b2, b3⟩ := fourth_holds α γ (off e ∘L L) (off e d) l hl0 fun x => (short _).trans (hl x)
  have fr : frob L - k * l ≤ frob (off e ∘L L) := by
    simp only [frob, ContinuousLinearMap.comp_apply, norm_off he, sum_sub_distrib]
    refine sub_le_sub_left ?_ _
    rw [sum_comm]
    refine (sum_le_sum (g := fun _ => l) fun i _ => ?_).trans_eq (by simp)
    simp only [← ContinuousLinearMap.adjoint_inner_left, (EuclideanSpace.basisFun α ℝ).sum_sq_inner_left]
    simpa [he.1 i] using adjoint_le hl0 hl (e i)
  have fr' : frob (off e ∘L L) ≤ frob L := sum_le_sum fun i _ => short _
  simp only [ContinuousLinearMap.comp_apply, ← _root_.map_add] at b1 b2 b3
  have e0 : ∀ x : Euc γ, ∑ i, ⟪e i, x⟫_ℝ ^ 2 / ‖x‖ ^ 2 = (‖x‖ ^ 2 - ‖off e x‖ ^ 2) / ‖x‖ ^ 2 := fun x => by
    rw [norm_off he, sub_sub_cancel, sum_div]
  have hi : Integrable (fun y => ∑ i, ⟪e i, d + L y⟫_ℝ ^ 2 / ‖d + L y‖ ^ 2) (normal α) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (by positivity), e0]
    exact div_le_one_of_le₀ (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)
  refine ⟨hi, ?_⟩
  set s := frob L
  set m := frob (off e ∘L L)
  set a := ‖off e d‖ ^ 2
  set a' := ‖d‖ ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  have ha' : 0 ≤ a' := sq_nonneg _
  have hσ : 0 < s - k * l := sub_pos.2 hk
  have hm : 0 < m := hσ.trans_le fr
  have hs : 0 < s := hm.trans_le fr'
  set κ := (s - k * l + 2 * l) / (s - k * l) with hκ
  have κ0 : 0 < κ := by positivity
  have lift : ∀ {a m : ℝ}, 0 ≤ a → s - k * l ≤ m → (a + m) ^ 2 + 2 * l * m + 4 * l * a ≤ κ * (a + m) ^ 2 := fun {a m} ha h => by
    rw [hκ, div_mul_eq_mul_div, le_div_iff₀ hσ]
    have h1 : (s - k * l) * (m + 2 * a) ≤ (a + m) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ m + 2 * a by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hl0]
  have i1 : Integrable (fun y => 1 - 2 * (1 / (κ * (a' + s))) * ‖off e (d + L y)‖ ^ 2) (normal α) :=
    (integrable_const _).sub ((b1.integrable one_le_two).const_mul _)
  have i2 : Integrable (fun y => (a' + s) / (a + m) * (‖off e (d + L y)‖ ^ 2) ^ 2) (normal α) := b1.integrable_sq.const_mul _
  have i3 : Integrable (fun y => (‖d + L y‖ ^ 2) ^ 2 / ((a' + s) / (a + m))) (normal α) := a1.integrable_sq.div_const _
  have i4 : Integrable (fun y => (1 / (κ * (a' + s))) ^ 2 * ((a' + s) / (a + m) * (‖off e (d + L y)‖ ^ 2) ^ 2 +
      (‖d + L y‖ ^ 2) ^ 2 / ((a' + s) / (a + m))) / 2) (normal α) := ((i2.add i3).const_mul _).div_const _
  refine (integral_mono hi (i1.add i4) fun y => (e0 _).trans_le
    (numbers (q := 1 / (κ * (a' + s))) (μ := (a' + s) / (a + m)) (sq_nonneg _) (short _) (by positivity))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add i1 i4, integral_sub (integrable_const _) ((b1.integrable one_le_two).const_mul _), integral_div,
    integral_const_mul, integral_const_mul, integral_add i2 i3, integral_const_mul, integral_div, b2]
  simp only [integral_const, probReal_univ, one_smul]
  have c1 := b3.trans (lift ha fr)
  have c2 := a3.trans (lift ha' (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hl0]))
  have c3 : (1 / (κ * (a' + s))) ^ 2 * ((a' + s) / (a + m) * (κ * (a + m) ^ 2) + κ * (a' + s) ^ 2 / ((a' + s) / (a + m))) / 2 =
      (a + m) / (κ * (a' + s)) := by field_simp; ring
  have c4 : (s - k * l) ^ 2 / ((s - k * l + 2 * l) * ((1 + r) * s)) ≤ (a + m) / (κ * (a' + s)) := by
    rw [show (s - k * l) ^ 2 / ((s - k * l + 2 * l) * ((1 + r) * s)) = (s - k * l) / (κ * ((1 + r) * s)) by
      rw [hκ]; field_simp]
    gcongr <;> linarith
  refine le_trans (add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left c1 (by positivity)) (div_le_div_of_nonneg_right c2 (by positivity))) (sq_nonneg _)) zero_le_two) _) ?_
  rw [c3, show 2 * (1 / (κ * (a' + s))) * (a + m) = 2 * ((a + m) / (κ * (a' + s))) by ring]
  linarith

end Angle

theorem angle_holds : Angle := by
  intro α γ _ _ L d k e m l r ho hn hm hl hl0 hk hd
  rcases hm.eq_or_lt with rfl | hm
  · have : ∀ i, e i = 0 := fun i => by simpa using hn i
    simp [this]
  have hs := sqrt_pos.2 hm
  have he : Orthonormal ℝ fun i => (√m)⁻¹ • e i := ⟨fun i => by
    rw [norm_smul, ← sqrt_sq (norm_nonneg (e i)), hn, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_cancel₀ hs.ne'],
    fun i j h => by simp only [real_inner_smul_left, real_inner_smul_right, ho h, mul_zero]⟩
  obtain ⟨i1, i2⟩ := Angle.unit L d he hl hl0 hk hd
  have e1 : ∀ x : Euc γ, ∑ i, ⟪e i, x⟫_ℝ ^ 2 / ‖x‖ ^ 2 = m * ∑ i, ⟪(√m)⁻¹ • e i, x⟫_ℝ ^ 2 / ‖x‖ ^ 2 := fun x => by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, mul_pow, inv_pow, sq_sqrt hm.le]; field_simp
  simp only [e1, integral_const_mul]
  exact ⟨i1.const_mul _, mul_le_mul_of_nonneg_left i2 hm.le⟩

end LowerBounds.Reject.Rests
