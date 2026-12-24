import LowerBounds.Reject.AnyLaw.Covariance.Proof.EventTail
import LowerBounds.Reject.Gauss.Proof.Numbers
/-! # A line in the squared length that lies over the function of one piece -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Covariance
open MeasureTheory ProbabilityTheory Real Set
open LowerBounds.Reject.Gauss (Vec phi level rarity)
open scoped ENNReal NNReal

theorem tail_le {K : ℝ} (hK : 0 < K) : tail K ≤ phi K / level K :=
  ENNReal.toReal_le_of_le_ofReal (div_pos (Gauss.phi_pos K) (Gauss.level_pos hK)).le (Gauss.tail_zero K hK)

/-- Mills's ratio from below. -/
theorem le_tail {K : ℝ} (hK : 1 ≤ K) : phi K / (K + 1 / K) ≤ tail K := by
  have key : ∀ y : ℝ, y * (y / (y ^ 2 + 1)) - (1 - y ^ 2) / (y ^ 2 + 1) ^ 2 = 1 - 2 / (y ^ 2 + 1) ^ 2 := fun y => by
    field_simp; ring
  have := Gauss.tail_eq (K := K) (fun y => y / (y ^ 2 + 1)) (fun y => (1 - y ^ 2) / (y ^ 2 + 1) ^ 2) (fun y _ => ?_)
    (by fun_prop) (fun y hy => ?_) (fun y hy => ?_)
  · rw [show phi K / (K + 1 / K) = K / (K ^ 2 + 1) * phi K by field_simp, tail, measureReal_def,
      ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _), ← this, ← setLIntegral_one]
    refine setLIntegral_mono' measurableSet_Ioi fun y _ => ?_
    rw [key y, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (sub_le_self _ (by positivity))
  · have h1 : HasDerivAt (fun y : ℝ => y ^ 2 + 1) (2 * y) y := by simpa using (hasDerivAt_pow 2 y).add_const 1
    exact HasDerivAt.congr_deriv ((hasDerivAt_id y).div h1 (by positivity)) (by simp only [id]; congr 1; ring)
  · have hy1 : 1 ≤ y := hK.trans (le_of_lt hy)
    rw [key y, sub_nonneg, div_le_one (by positivity)]
    nlinarith [one_le_pow₀ (n := 2) hy1, sq_nonneg (y ^ 2)]
  · have hy0 : 0 < y := by linarith
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg y, mul_pos hy0 (mul_pos hy0 hy0)]

theorem level_le_depth {K : ℝ} (hK : 1 ≤ K) : level K ≤ depth K := by
  have h := tail_le (K := K) (by linarith)
  rw [le_div_iff₀ (Gauss.level_pos (by linarith))] at h
  rw [depth, le_div_iff₀ (tail_pos K), mul_comm]; exact h

theorem depth_le {K : ℝ} (hK : 1 ≤ K) : depth K ≤ K + 1 / K := by
  have h := le_tail hK
  rw [div_le_iff₀ (by positivity)] at h
  rw [depth, div_le_iff₀ (tail_pos K), mul_comm]; exact h

/-- What the error gains at the fraction `tail K` is at most what it gains in the Gaussian bounds at the cut `K`. -/
theorem gain_tail_le (ε : ℝ) {K : ℝ} (hK : 1 ≤ K) : gain ε (tail K) ≤ Gauss.gain ε K := by
  have h1 : 1 / tail K ≤ rarity K := by
    refine (one_div_le_one_div_of_le (div_pos (Gauss.phi_pos K) (by positivity)) (le_tail hK)).trans_eq ?_
    rw [Gauss.phi_eq, rarity, neg_div, exp_neg]; field_simp
  have h2 : 1 / √(tail K) ≤ √(rarity K) := by
    rw [← sqrt_one, ← sqrt_div zero_le_one]; exact sqrt_le_sqrt h1
  unfold gain Gauss.gain; gcongr

theorem sub_sq_le_log {x : ℝ} (hx : 0 ≤ x) : x - x ^ 2 / 2 ≤ log (1 + x) := by
  refine le_trans ?_ (le_log_one_add_of_nonneg hx)
  rw [le_div_iff₀ (by positivity)]; nlinarith [mul_nonneg hx (mul_nonneg hx hx)]

/-- The logarithm of the function lies under a parabola in `l`. -/
theorem fall_le_exp {R : ℕ} {n τ K k₁ h p q A l : ℝ} {Ω : Fin R → ℝ} (hn : 0 < n) (hτ : 0 < τ) (hΩ : ∀ r, 0 ≤ Ω r)
    (hl : l = depth K / (A + k₁ * h)) (hl0 : 0 ≤ l) (hp : p ≤ ∑ r, Ω r - h)
    (hq : (K * h) ^ 2 / 8 + τ / n * ∑ r, Ω r ^ 2 ≤ q) : fall n τ K k₁ h Ω A ≤ exp (-(p * l) + q * l ^ 2) := by
  have one : ∀ r, (1 + 2 * l * τ * Ω r / n) ^ (-(n / (2 * τ))) ≤ exp (-(l * Ω r) + l ^ 2 * (τ / n * Ω r ^ 2)) := fun r => by
    have h0 : 0 ≤ 2 * l * τ * Ω r / n := by have := hΩ r; positivity
    rw [rpow_def_of_pos (by linarith), exp_le_exp]
    refine (mul_le_mul_of_nonpos_right (sub_sq_le_log h0) (neg_nonpos.2 (by positivity))).trans_eq ?_
    field_simp; ring
  simp only [fall, ← hl]
  refine (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun r _ => rpow_nonneg (by have := hΩ r; positivity) _)
    fun r _ => one r) (exp_pos _).le).trans ?_
  rw [← exp_sum, ← exp_add, exp_le_exp, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left hp hl0, mul_le_mul_of_nonneg_left hq (sq_nonneg l)]

theorem log_le_second {u U : ℝ} (hu : 0 < u) (hU : u ≤ U) (h1 : 1 ≤ U) : log u ≤ u - 1 - (u - 1) ^ 2 / (2 * U) := by
  rcases le_total u 1 with h | h
  · have h2 := le_log_one_add_of_nonneg (x := 1 / u - 1) (by rw [sub_nonneg, le_div_iff₀ hu]; linarith)
    rw [add_sub_cancel, one_div, log_inv, show 2 * (u⁻¹ - 1) / (u⁻¹ - 1 + 2) = 2 * (1 - u) / (1 + u) by field_simp; ring] at h2
    have h3 : (u - 1) ^ 2 / (2 * U) ≤ (u - 1) ^ 2 / (1 + u) := by gcongr; linarith
    have h4 : 2 * (1 - u) / (1 + u) = 1 - u + (u - 1) ^ 2 / (1 + u) := by field_simp; ring
    linarith
  · have h2 : log u ≤ (u - u⁻¹) / 2 := by
      rw [← sinh_log hu]; exact self_le_sinh_iff.2 (log_nonneg h)
    have h3 : (u - 1) ^ 2 / (2 * U) ≤ (u - 1) ^ 2 / (2 * u) := by gcongr
    have h4 : (u - u⁻¹) / 2 = u - 1 - (u - 1) ^ 2 / (2 * u) := by field_simp; ring
    linarith

/-- The exponential of the parabola lies under the power of `1 / l` that touches it at `l₀`, up to `l₁`. -/
theorem exp_le_power {p q l l₀ l₁ : ℝ} (hq : 0 ≤ q) (hl : 0 < l) (h0 : 0 < l₀) (h1 : l ≤ l₁) (h2 : l₀ ≤ l₁)
    (hp : 2 * q * (l₀ + l₁) ≤ p) :
    exp (-(p * l) + q * l ^ 2) ≤ exp (-(p * l₀) + q * l₀ ^ 2) * (l₀ / l) ^ (l₀ * (p - 2 * q * l₀)) := by
  have hu := log_le_second (u := l / l₀) (U := l₁ / l₀) (by positivity) (by gcongr) ((one_le_div h0).2 h2)
  have hl₁ : 0 < l₁ := h0.trans_le h2
  have hm : 2 * q * l₁ ≤ p - 2 * q * l₀ := by linarith
  have hm0 : 0 ≤ l₀ * (p - 2 * q * l₀) := mul_nonneg h0.le (le_trans (by positivity) hm)
  rw [rpow_def_of_pos (by positivity), ← exp_add, exp_le_exp, ← inv_div, log_inv]
  have h3 := mul_le_mul_of_nonneg_right hu hm0
  have h4 : q * (l - l₀) ^ 2 ≤ (l / l₀ - 1) ^ 2 / (2 * (l₁ / l₀)) * (l₀ * (p - 2 * q * l₀)) := by
    rw [show (l / l₀ - 1) ^ 2 / (2 * (l₁ / l₀)) * (l₀ * (p - 2 * q * l₀)) = (p - 2 * q * l₀) / (2 * l₁) * (l - l₀) ^ 2 by
      field_simp]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [le_div_iff₀ (by positivity)]; linarith
  have h5 : (l / l₀ - 1) * (l₀ * (p - 2 * q * l₀)) = (l - l₀) * (p - 2 * q * l₀) := by field_simp
  nlinarith

/-- **The line.** It touches near `A₀`, where `l₀` is the value of `l` or less. Here `c` bounds the function there, and `m ≤ 2`
is the power. -/
theorem fall_le_line {R : ℕ} {n τ K k₁ k₂ h p q l₀ A₀ m c : ℝ} {Ω : Fin R → ℝ} (hn : 0 < n) (hτ : 0 < τ)
    (hΩ : ∀ r, 0 ≤ Ω r) (hK : 1 ≤ K) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hh : 0 < h) (hp : p ≤ ∑ r, Ω r - h)
    (hq : (K * h) ^ 2 / 8 + τ / n * ∑ r, Ω r ^ 2 ≤ q) (hA₀ : k₂ * h ≤ A₀) (h0 : 0 < l₀)
    (hl₀ : l₀ * (A₀ + k₁ * h) ≤ level K) (hpq : 2 * q * (l₀ + (K + 1 / K) / ((k₁ + k₂) * h)) ≤ p)
    (hm : m = l₀ * (p - 2 * q * l₀)) (hm2 : m ≤ 2) (hc : exp (-(p * l₀) + q * l₀ ^ 2) ≤ c) {A : ℝ} (hA : k₂ * h ≤ A) :
    fall n τ K k₁ h Ω A ≤ c * (1 - m / 2 * (A₀ / (A₀ + k₁ * h))) + c * (m / 2 / (A₀ * (A₀ + k₁ * h))) * A ^ 2 := by
  have hL := level_le_depth hK
  have hL0 := (Gauss.level_pos (K := K) (by linarith)).trans_le hL
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hA₀0 : 0 < A₀ := lt_of_lt_of_le (by positivity) hA₀
  have hq0 : 0 ≤ q := le_trans (by have := Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) => sq_nonneg (Ω r); positivity) hq
  have top : ∀ {a : ℝ}, k₂ * h ≤ a → depth K / (a + k₁ * h) ≤ (K + 1 / K) / ((k₁ + k₂) * h) := fun ha =>
    div_le_div₀ (by positivity) (depth_le hK) (by positivity) (by linarith)
  have h2 : l₀ ≤ depth K / (A₀ + k₁ * h) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hl : 0 < depth K / (A + k₁ * h) := by positivity
  have hm0 : 0 ≤ m := by
    have : 0 ≤ 2 * q * ((K + 1 / K) / ((k₁ + k₂) * h)) := by positivity
    rw [hm]; exact mul_nonneg h0.le (by linarith)
  have hc0 : 0 ≤ c := (exp_pos _).le.trans hc
  refine (fall_le_exp hn hτ hΩ rfl hl.le hp hq).trans
    ((exp_le_power hq0 hl h0 (top hA) (h2.trans (top hA₀)) hpq).trans ?_)
  have h3 : (l₀ / (depth K / (A + k₁ * h))) ^ 2 ≤ (A ^ 2 / A₀ + k₁ * h) / (A₀ + k₁ * h) := by
    have h4 : l₀ / (depth K / (A + k₁ * h)) ≤ (A + k₁ * h) / (A₀ + k₁ * h) := by
      refine (div_le_div_of_nonneg_right h2 hl.le).trans_eq ?_
      field_simp
    refine (pow_le_pow_left₀ (by positivity) h4 2).trans ?_
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), sq (A₀ + _), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h5 : (A ^ 2 / A₀ + k₁ * h) * (A₀ + k₁ * h) - (A + k₁ * h) ^ 2 = k₁ * h * (A - A₀) ^ 2 / A₀ := by field_simp; ring
    have : 0 ≤ k₁ * h * (A - A₀) ^ 2 / A₀ := by positivity
    linarith
  rw [← hm, show m = 2 * (m / 2) by ring, rpow_mul (by positivity), rpow_two, show 2 * (m / 2) / 2 = m / 2 by ring]
  have h6 := Gauss.rpow_le_tangent (sq_nonneg (l₀ / (depth K / (A + k₁ * h)))) (p := m / 2) (by positivity) (by linarith)
  have h7 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ m / 2)
  refine (mul_le_mul hc (h6.trans (add_le_add_right h7 _)) (by positivity) hc0).trans_eq ?_
  field_simp; ring

/-- A line over the function bounds the mean. -/
theorem Under.le_line {μ : ℝ≥0∞} {F : ℝ → ℝ} {e a c₀ c₁ : ℝ} (h : Under μ F e a) (h0 : 0 ≤ c₀) (h1 : 0 ≤ c₁) (he : 0 ≤ e)
    (hF : ∀ A, a ≤ A → F A ≤ c₀ + c₁ * A ^ 2) : μ ≤ ENNReal.ofReal (c₀ + c₁ * (1 + a ^ 2) + e) := by
  obtain ⟨ν, hν, ha, hs, hm⟩ := h
  refine hm.trans ?_
  rw [ENNReal.ofReal_add (by positivity) he, ENNReal.ofReal_add h0 (by positivity), ENNReal.ofReal_mul h1]
  refine add_le_add_left ?_ _
  calc ∫⁻ A, ENNReal.ofReal (min 1 (F A)) ∂ν
      ≤ ∫⁻ A, ENNReal.ofReal c₀ + ENNReal.ofReal c₁ * ENNReal.ofReal (A ^ 2) ∂ν := by
        refine lintegral_mono_ae (ha.mono fun A hA => ?_)
        rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_add h0 (by positivity)]
        exact ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (hF A hA))
    _ ≤ _ := by
        rw [lintegral_add_left measurable_const, lintegral_const_mul _ (by fun_prop), lintegral_const, measure_univ, mul_one]
        gcongr

theorem rest_nonneg {K k₁ k₂ ν h s : ℝ} (hν : 0 ≤ ν) : 0 ≤ rest K k₁ k₂ ν h s := by
  have := tail_nonneg k₁; have := tail_nonneg (k₂ - K); have := tail_nonneg K
  unfold rest; positivity

/-- **One piece, with numbers `Ω` that are fixed ahead of the covariance.** If `∑ Ω_r² / B_r ≤ a` for any `a > 0`, a line over
the function bounds the mass of the envelope by its value at `a + (k₂ h)²`, plus the rest. -/
theorem piece_le (H : OnePiece) {R n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {f : Vec R n → ℝ≥0} {ρ Ω : Fin R → ℝ}
    {τ K k₁ k₂ ν h a c₀ c₁ : ℝ} (hn : 0 < n) (hτ : 0 < τ) (hC : ChallengeOk τ C) (hf : Measurable f) (hf1 : ∫⁻ y, f y = 1)
    (hρ : ∀ r, 0 < ρ r) (hK : 1 ≤ K) (hk₁ : 0 < k₁) (hk₂ : K < k₂) (hν : (K + 1 / K) / (k₂ - K) ≤ ν) (hΩ : ∀ r, 0 ≤ Ω r)
    (ha : 0 < a) (hs : ∑ r, ENNReal.ofReal ((Ω r / (n * τ * ρ r)) ^ 2) * trace C (volume.withDensity fun y => f y) r ≤
      ENNReal.ofReal a) (hh : 0 < h) (hΩh : ∀ r, τ * Ω r / n ≤ h) (h0 : 0 ≤ c₀) (h1 : 0 ≤ c₁)
    (hF : ∀ A, k₂ * h ≤ A → fall n τ K k₁ h Ω A ≤ c₀ + c₁ * A ^ 2) :
    ∫⁻ z, envelope (keyDist n ρ) (tail K) (fun u => f (z - mul C u)) ≤
      ENNReal.ofReal (c₀ + c₁ * (a + (k₂ * h) ^ 2) + rest K k₁ k₂ ν h (∑ r, Ω r)) := by
  obtain ⟨s, hs0, rfl⟩ : ∃ s, 0 < s ∧ a = s ^ 2 := ⟨√a, sqrt_pos.2 ha, (sq_sqrt ha.le).symm⟩
  have hν' : depth K / (k₂ - K) ≤ ν := (div_le_div_of_nonneg_right (depth_le hK) (by linarith)).trans hν
  have hν0 : 0 ≤ ν := le_trans (div_nonneg (by positivity) (by linarith)) hν
  have main := H R n C f ρ (fun r => Ω r / s) τ K k₁ k₂ ν (h / s) hn hτ hC hf hf1 hρ (by linarith) hk₁ hk₂ hν'
    (fun r => div_nonneg (hΩ r) hs0.le) ?_ (by positivity) fun r => ?_
  · refine (main.le_line (c₁ := c₁ * s ^ 2) h0 (by positivity) (rest_nonneg hν0) fun A hA => ?_).trans_eq ?_
    · have hA' : k₂ * h ≤ s * A := by rwa [← mul_div_assoc, div_le_iff₀ hs0, mul_comm A] at hA
      have hpos : 0 < s * A + k₁ * h := by nlinarith [mul_pos hk₁ hh, mul_pos (show 0 < k₂ by linarith) hh]
      have e : depth K / (A + k₁ * (h / s)) = s * (depth K / (s * A + k₁ * h)) := by
        rw [show A + k₁ * (h / s) = (s * A + k₁ * h) / s by field_simp]; field_simp
      refine le_of_eq_of_le ?_ ((hF _ hA').trans_eq (by ring))
      simp only [fall, e]
      congr 1
      · congr 1; field_simp
      · exact Finset.prod_congr rfl fun r _ => by congr 1; field_simp
    · congr 2
      · field_simp
      · simp only [rest, ← Finset.sum_div]; congr 3; field_simp
  · have e : ∀ r, ENNReal.ofReal ((Ω r / s / (n * τ * ρ r)) ^ 2) =
        ENNReal.ofReal (1 / s ^ 2) * ENNReal.ofReal ((Ω r / (n * τ * ρ r)) ^ 2) := fun r => by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    simp_rw [e, mul_assoc, ← Finset.mul_sum]
    simp_rw [mul_assoc] at hs
    refine (mul_le_mul_right hs _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel (by positivity), ENNReal.ofReal_one]
  · exact le_of_eq_of_le (by ring) (div_le_div_of_nonneg_right (hΩh r) hs0.le)

end LowerBounds.Reject.AnyLaw.Covariance
