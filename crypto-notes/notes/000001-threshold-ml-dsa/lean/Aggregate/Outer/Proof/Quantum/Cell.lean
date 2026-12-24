import Quantum.Proof.Compressed.LiftCell
open Compressed

open Classical Finset
open scoped ComplexConjugate

namespace Aggregate.Iop.Oracle.Flow

variable {C V B B' W L : Type} [Fintype C] [Fintype V] [Fintype B] [Fintype B'] [Fintype W]

theorem bessel_two [Nonempty V] (g χ : V → ℂ) (h1 : ∀ u, ‖χ u‖ = 1) (h0 : ∑ u, χ u = 0) :
    ‖(∑ u, g u) / Fintype.card V‖ ^ 2 + ‖(∑ u, χ u * g u) / Fintype.card V‖ ^ 2 ≤
      (∑ u, ‖g u‖ ^ 2) / Fintype.card V := by
  have hM : (0 : ℝ) < Fintype.card V := card_pos'
  have hM' : (Fintype.card V : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  set α := (∑ u, g u) / Fintype.card V with hα
  set β := (∑ u, χ u * g u) / Fintype.card V with hβ
  have e1 : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
    intro z; rw [Complex.conj_mul']; push_cast; rfl
  have c1 : ∀ u, conj (χ u) * χ u = 1 := fun u => by rw [← e1, h1]; simp
  have s1 : ∑ u, g u = Fintype.card V * α := by rw [hα]; field_simp
  have s2 : ∑ u, χ u * g u = Fintype.card V * β := by rw [hβ]; field_simp
  have s1' : ∑ u, conj (g u) = Fintype.card V * conj α := by rw [← map_sum, s1]; simp
  have s2' : ∑ u, conj (χ u) * conj (g u) = Fintype.card V * conj β := by
    simp only [← map_mul]; rw [← map_sum, s2]; simp
  have h0' : ∑ u, conj (χ u) = 0 := by rw [← map_sum, h0]; simp
  have key : ∑ u, ‖g u - α - β * conj (χ u)‖ ^ 2 =
      ∑ u, ‖g u‖ ^ 2 - Fintype.card V * (‖α‖ ^ 2 + ‖β‖ ^ 2) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add, e1,
      Complex.ofReal_natCast]
    have : ∀ u, conj (g u - α - β * conj (χ u)) * (g u - α - β * conj (χ u)) =
        conj (g u) * g u - α * conj (g u) - β * (conj (χ u) * conj (g u)) - conj α * g u +
          conj α * α + conj α * β * conj (χ u) - conj β * (χ u * g u) + conj β * α * χ u +
          conj β * β := by
      intro u
      simp only [map_sub, map_mul, Complex.conj_conj]
      linear_combination (conj β * β) * c1 u
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, s1, s2, s1', s2', h0, h0',
      sum_const, card_univ, nsmul_eq_mul]
    ring
  have : 0 ≤ ∑ u, ‖g u - α - β * conj (χ u)‖ ^ 2 := by positivity
  rw [le_div_iff₀ hM]
  linarith

theorem flat_add_flat [Nonempty V] (f : (C → V) → ℂ) (ph : C → V → ℂ) (h1 : ∀ c u, ‖ph c u‖ = 1)
    (j : C) (hj : ∑ u, ph j u = 0) :
    flat j f + flat j (fun h => (∏ c, ph c (h c)) * f h) ≤ ∑ h, ‖f h‖ ^ 2 := by
  rw [sum_fibre j (fun h => ‖f h‖ ^ 2), flat, flat, ← sum_add_distrib]
  refine sum_le_sum fun h _ => ?_
  refine le_trans (le_of_eq ?_) (bessel_two (fun u => f (Function.update h j u)) (ph j) (h1 j) hj)
  simp only [avg, phase_update, mul_assoc, ← mul_sum, mul_div_assoc, norm_mul, norm_prod, h1]
  simp

theorem rough_le [Nonempty V] (f : (C → V) → ℂ) (j : C) : rough j f ≤ ∑ h, ‖f h‖ ^ 2 := by
  have hM : (0 : ℝ) < Fintype.card V := card_pos'
  have hM' : (Fintype.card V : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [sum_fibre j (fun h => ‖f h‖ ^ 2), rough, sum_fibre j]
  refine sum_le_sum fun h _ => div_le_div_of_nonneg_right ?_ hM.le
  simp only [avg_update]
  set α := avg j f h with hα
  have s1 : ∑ u, f (Function.update h j u) = Fintype.card V * α := by
    rw [hα, avg]; field_simp
  have : ∑ u, ‖f (Function.update h j u) - α‖ ^ 2 =
      ∑ u, ‖f (Function.update h j u)‖ ^ 2 - Fintype.card V * ‖α‖ ^ 2 := by
    have e : ∀ z : ℂ, ‖z - α‖ ^ 2 = ‖z‖ ^ 2 - 2 * (conj α * z).re + ‖α‖ ^ 2 := by
      intro z
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← Complex.re_sum, s1, sum_const,
      card_univ, nsmul_eq_mul]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.natCast_re, Complex.natCast_im]
    ring
  rw [this]
  have : 0 ≤ Fintype.card V * ‖α‖ ^ 2 := by positivity
  linarith

end Aggregate.Iop.Oracle.Flow
