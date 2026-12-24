import Quantum.Proof.WalkCallSlice
open Compressed
noncomputable section
open Classical Finset
open scoped ComplexConjugate
namespace MoulinMajority.Mix
open Common.Walk
variable {V : Type} [Fintype V] [Nonempty V]

theorem norm_sq_split (f m x : ℂ) (h : x = f - m) : ‖f‖ ^ 2 = ‖m‖ ^ 2 + 2 * (conj m * x).re + ‖x‖ ^ 2 := by
  subst h
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

theorem cross_le (m x : ℂ) (a Δ : ℝ) (ha : |a| ≤ Δ) : 2 * a * (conj m * x).re ≤ Δ ^ 2 * ‖m‖ ^ 2 + ‖x‖ ^ 2 := by
  have h1 : |(conj m * x).re| ≤ ‖m‖ * ‖x‖ := by
    have := Complex.abs_re_le_norm (conj m * x)
    rwa [norm_mul, Complex.norm_conj] at this
  have h3 : a * (conj m * x).re ≤ Δ * (‖m‖ * ‖x‖) := by
    have e : a * (conj m * x).re ≤ |a| * |(conj m * x).re| := by rw [← abs_mul]; exact le_abs_self _
    exact e.trans (mul_le_mul ha h1 (abs_nonneg _) ((abs_nonneg a).trans ha))
  nlinarith [sq_nonneg (Δ * ‖m‖ - ‖x‖)]

theorem slice_weight (f : V → ℂ) (al : ℂ) (xi : V → ℂ) (wE : ℝ) (w w' : V → ℝ) (S : Set V) (g Δ : ℝ) (hΔ : 0 ≤ Δ)
    (hS : (chance S : ℝ) ≤ g) (out : ∀ u, u ∉ S → w' u = wE ∧ wE ≤ w u)
    (inn : ∀ u ∈ S, w' u + 1 ≤ w u ∧ |w' u - wE| ≤ Δ)
    (hal : al = (∑ u, f u) / (√(Fintype.card V) : ℝ)) (hxi : ∀ u, xi u = f u - (∑ u, f u) / Fintype.card V) :
    ∑ u, w' u * ‖f u‖ ^ 2 ≤ wE * ‖al‖ ^ 2 + ∑ u, w u * ‖xi u‖ ^ 2 + (Δ + Δ ^ 2) * g * ‖al‖ ^ 2 := by
  set m : ℂ := (∑ u, f u) / Fintype.card V with hm
  obtain ⟨n1, -⟩ := slice_norms f al m xi rfl hal hxi
  have hM : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hM' : (Fintype.card V : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have s1 : ∑ u, f u = Fintype.card V * m := by rw [hm]; field_simp
  have sx : ∑ u, xi u = 0 := by simp [hxi, s1]
  have point : ∀ u, w' u * ‖f u‖ ^ 2 ≤ wE * ‖m‖ ^ 2 + 2 * wE * (conj m * xi u).re + w u * ‖xi u‖ ^ 2 +
      (if u ∈ S then (Δ + Δ ^ 2) * ‖m‖ ^ 2 else 0) := by
    intro u
    rw [norm_sq_split (f u) m (xi u) (hxi u)]
    have x0 : 0 ≤ ‖xi u‖ ^ 2 := by positivity
    have m0 : 0 ≤ ‖m‖ ^ 2 := by positivity
    by_cases hu : u ∈ S
    · obtain ⟨d1, d2⟩ := inn u hu
      have c := cross_le m (xi u) (w' u - wE) Δ d2
      have a1 : (w' u - wE) * ‖m‖ ^ 2 ≤ Δ * ‖m‖ ^ 2 :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans d2) m0
      have a2 : w' u * ‖xi u‖ ^ 2 ≤ (w u - 1) * ‖xi u‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) x0
      simp only [hu, if_true]
      nlinarith
    · obtain ⟨d1, d2⟩ := out u hu
      have a2 : wE * ‖xi u‖ ^ 2 ≤ w u * ‖xi u‖ ^ 2 := mul_le_mul_of_nonneg_right d2 x0
      simp only [hu, if_false, d1]
      nlinarith
  have total := sum_le_sum fun u (_ : u ∈ univ) => point u
  have e1 : ∑ u, (wE * ‖m‖ ^ 2 + 2 * wE * (conj m * xi u).re + w u * ‖xi u‖ ^ 2 +
      (if u ∈ S then (Δ + Δ ^ 2) * ‖m‖ ^ 2 else 0)) = wE * ‖al‖ ^ 2 + ∑ u, w u * ‖xi u‖ ^ 2 +
      (Δ + Δ ^ 2) * ‖m‖ ^ 2 * ∑ u, (if u ∈ S then (1 : ℝ) else 0) := by
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← Complex.re_sum, sx, n1]
    rw [mul_sum]
    simp only [mul_ite, mul_one, mul_zero, Complex.zero_re]
    ring
  have hc : ∑ u, (if u ∈ S then (1 : ℝ) else 0) ≤ g * Fintype.card V := by
    rw [chance_eq, div_le_iff₀ hM] at hS; exact hS
  have hD : 0 ≤ (Δ + Δ ^ 2) * ‖m‖ ^ 2 := by positivity
  have e2 : (Δ + Δ ^ 2) * ‖m‖ ^ 2 * (g * Fintype.card V) = (Δ + Δ ^ 2) * g * ‖al‖ ^ 2 := by rw [n1]; ring
  rw [e1] at total
  nlinarith [mul_le_mul_of_nonneg_left hc hD]
end MoulinMajority.Mix
