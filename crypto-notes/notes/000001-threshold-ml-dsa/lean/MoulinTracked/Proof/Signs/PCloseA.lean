import MoulinTracked.Proof.Signs.BlkDefs

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs

open Moulin.Proof.Renyi.Ad

variable {P : Type} [Fintype P] {𝔄 : Type} [Fintype 𝔄]

noncomputable def delE (eb ω : ℝ) (Wc : ℕ → ℝ) (θ : ℕ → ℕ) (q : ℕ → P → ℕ) (t : ℕ → P → ℝ)
    (Nv : ℕ → P → ℝ) (i : ℕ) : ℝ :=
  eb ^ (θ i * (θ i + 1) / 2) / Wc i ^ θ i +
    ∑ π, (Wc i * ω ^ (2 * q i π) + 1) * (Nv i π / t i π) ^ (2 * q i π)

noncomputable def zLin (q : P → ℕ) (N M : P → ℝ) (ω eb : ℝ) (t : P → ℝ) : ℝ :=
  ∑ π, ω ^ q π * ((N π ^ (2 * q π) / M π ^ q π + M π ^ q π) / 2) * ((1 + eb) / 2) / t π ^ (q π - 1)

lemma amgm {a b : ℝ} (hb : 0 < b) : a ≤ (a ^ 2 / b + b) / 2 := by
  have : 0 ≤ (a - b) ^ 2 / b := div_nonneg (sq_nonneg _) hb.le
  have e : (a ^ 2 / b + b) / 2 - a = (a - b) ^ 2 / b / 2 := by field_simp; ring
  linarith

lemma zOf_le_zLin (q : P → ℕ) {N M : P → ℝ} {ω eb : ℝ} {t : P → ℝ} (hM : ∀ π, 0 < M π)
    (hω : 0 ≤ ω) (heb : 0 ≤ 1 + eb) (ht : ∀ π, 0 < t π) :
    zOf (ncOf q N) ω eb t ≤ zLin q N M ω eb t := by
  unfold zOf zLin ncOf
  refine sum_le_sum fun π _ => ?_
  have h1 : N π ^ q π ≤ (N π ^ (2 * q π) / M π ^ q π + M π ^ q π) / 2 := by
    have := amgm (a := N π ^ q π) (pow_pos (hM π) (q π))
    rwa [← pow_mul, mul_comm (q π) 2] at this
  have ht' := pow_pos (ht π) (q π - 1)
  rw [mul_pow]
  gcongr

lemma E_zLin (u : 𝔄 → ℝ) (hu0 : ∀ x, 0 ≤ u x) (hu : ∑ x, u x = 1) (q : P → ℕ) (Nx : 𝔄 → P → ℝ)
    {M : P → ℝ} {ω eb : ℝ} {t : P → ℝ} (hM : ∀ π, 0 < M π) (hω : 0 ≤ ω) (heb : 0 ≤ 1 + eb)
    (ht : ∀ π, 0 < t π) (hE : ∀ π, ∑ x, u x * Nx x π ^ (2 * q π) ≤ M π ^ (2 * q π)) :
    ∑ x, u x * zLin q (Nx x) M ω eb t ≤ zOf (ncOf q M) ω eb t := by
  unfold zLin zOf ncOf
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun π _ => ?_
  set c := ω ^ q π * ((1 + eb) / 2) / t π ^ (q π - 1) with hc
  have hc0 : 0 ≤ c := by have := ht π; positivity
  have e : ∀ x, u x * (ω ^ q π * ((Nx x π ^ (2 * q π) / M π ^ q π + M π ^ q π) / 2) * ((1 + eb) / 2) /
      t π ^ (q π - 1)) = c / 2 / M π ^ q π * (u x * Nx x π ^ (2 * q π)) + c / 2 * M π ^ q π * u x :=
    fun x => by have := pow_pos (hM π) (q π); field_simp; ring
  simp only [e, sum_add_distrib, ← mul_sum, hu, mul_one]
  have hMq := pow_pos (hM π) (q π)
  have h2 : c / 2 / M π ^ q π * ∑ x, u x * Nx x π ^ (2 * q π) ≤ c / 2 / M π ^ q π * M π ^ (2 * q π) :=
    mul_le_mul_of_nonneg_left (hE π) (by positivity)
  have e2 : c / 2 / M π ^ q π * M π ^ (2 * q π) = c / 2 * M π ^ q π := by
    rw [mul_comm 2 (q π), pow_mul]; field_simp
  have e3 : (ω * M π) ^ q π * ((1 + eb) / 2) / t π ^ (q π - 1) = c * M π ^ q π := by
    rw [hc, mul_pow]; ring
  rw [e3]
  linarith

lemma cs3 {a b c wa wb wc : ℝ} (ha : 0 < wa) (hb : 0 < wb) (hc : 0 < wc) :
    (a + b + c) ^ 2 ≤ (wa + wb + wc) * (a ^ 2 / wa + b ^ 2 / wb + c ^ 2 / wc) := by
  set x := a / wa; set y := b / wb; set z := c / wc
  have ea : a = wa * x := by simp only [x]; field_simp
  have eb : b = wb * y := by simp only [y]; field_simp
  have ec : c = wc * z := by simp only [z]; field_simp
  have e : a ^ 2 / wa + b ^ 2 / wb + c ^ 2 / wc = wa * x ^ 2 + wb * y ^ 2 + wc * z ^ 2 := by
    rw [ea, eb, ec]; field_simp
  rw [e, ea, eb, ec]
  nlinarith [mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg (x - y)),
    mul_nonneg (mul_nonneg ha.le hc.le) (sq_nonneg (x - z)),
    mul_nonneg (mul_nonneg hb.le hc.le) (sq_nonneg (y - z))]

noncomputable def QF (μ cc xs NA X Y : ℝ) : ℝ := (μ + xs + cc * NA) * (μ + X ^ 2 / xs + cc * Y ^ 2 / NA)

lemma le_QF {μ cc xs NA X Y : ℝ} (hμ : 0 < μ) (hc : 0 < cc) (hx : 0 < xs) (hN : 0 < NA) :
    (μ + X + cc * Y) ^ 2 ≤ QF μ cc xs NA X Y := by
  have h := cs3 (a := μ) (b := X) (c := cc * Y) hμ hx (mul_pos hc hN)
  have e : μ ^ 2 / μ = μ := by field_simp
  have e2 : (cc * Y) ^ 2 / (cc * NA) = cc * Y ^ 2 / NA := by field_simp
  rw [e, e2] at h
  exact h

lemma E_QF (u : 𝔄 → ℝ) (hu : ∑ x, u x = 1) {μ cc xs NA : ℝ} (X Y : 𝔄 → ℝ)
    (hμ : 0 < μ) (hc : 0 < cc) (hx : 0 < xs) (hN : 0 < NA)
    (hX : ∑ x, u x * X x ^ 2 ≤ xs ^ 2) (hY : ∑ x, u x * Y x ^ 2 ≤ NA ^ 2) :
    ∑ x, u x * QF μ cc xs NA (X x) (Y x) ≤ (μ + xs + cc * NA) ^ 2 := by
  set W := μ + xs + cc * NA with hW
  have w0 : 0 ≤ W := by positivity
  have e : ∀ x, u x * QF μ cc xs NA (X x) (Y x) =
      W * μ * u x + W / xs * (u x * X x ^ 2) + W * cc / NA * (u x * Y x ^ 2) :=
    fun x => by unfold QF; rw [← hW]; field_simp
  simp only [e, sum_add_distrib, ← mul_sum, hu, mul_one]
  have h1 := mul_le_mul_of_nonneg_left hX (div_nonneg w0 hx.le)
  have h2 := mul_le_mul_of_nonneg_left hY (div_nonneg (mul_nonneg w0 hc.le) hN.le)
  have e1 : W / xs * xs ^ 2 = W * xs := by field_simp
  have e2 : W * cc / NA * NA ^ 2 = W * (cc * NA) := by field_simp
  have e3 : W * μ + W * xs + W * (cc * NA) = W ^ 2 := by rw [hW]; ring
  linarith

end MoulinTracked.Proof.Signs
