import Graupel.Statement.Table
import Common.Tools.LatticeSplit
/-! # The product by tp on the four coordinates of ℤ[ζ₅]: its matrix, its norm and its cosets -/
noncomputable section
namespace Graupel.Cosets
open Finset Matrix Common.Lattice

/-- The matrix of the product by tp. -/
def matrix : Matrix (Fin 4) (Fin 4) ℤ := !![9, -25, 25, 0; 0, -16, 25, -25; 25, 0, 9, -25; 25, -25, 0, -16]
theorem matrix_apply (u : Fin 4 → ℤ) : matrix *ᵥ u = ![9 * u 0 - 25 * u 1 + 25 * u 2, -16 * u 1 + 25 * u 2 - 25 * u 3,
    25 * u 0 + 9 * u 2 - 25 * u 3, 25 * u 0 - 25 * u 1 - 16 * u 3] := by
  funext a; fin_cases a <;> simp [matrix, mulVec, dotProduct, Fin.sum_univ_four] <;> ring
theorem matrix_mulVec (u : Zeta5) : matrix *ᵥ u = zeta5Mul tp u := by
  rw [matrix_apply]
  funext a; fin_cases a <;> simp [zeta5Mul, tp, Fin.sum_univ_four] <;> ring
theorem det_matrix : matrix.det = 769 ^ 2 := by decide
theorem isUnit_det : IsUnit (real matrix).det := by
  rw [real, ← RingHom.mapMatrix_apply, ← RingHom.map_det, det_matrix]; simp

/-- The product stretches no vector by more than 62.745, and neither does its transpose. -/
theorem norm_le (u : Fin 4 → ℝ) : (real matrix *ᵥ u) ⬝ᵥ (real matrix *ᵥ u) ≤ 62.745 ^ 2 * (u ⬝ᵥ u) ∧
    ((real matrix)ᵀ *ᵥ u) ⬝ᵥ ((real matrix)ᵀ *ᵥ u) ≤ 62.745 ^ 2 * (u ⬝ᵥ u) := by
  simp only [matrix, real, mulVec, dotProduct, Fin.sum_univ_four, transpose_apply, map_apply, of_apply, cons_val',
    Matrix.cons_val, cons_val_fin_one, eq_intCast]
  push_cast
  generalize u 0 = a, u 1 = b, u 2 = c, u 3 = d
  constructor
  · nlinarith [sq_nonneg (a + c), sq_nonneg (b + d), sq_nonneg (a - c), sq_nonneg (b - d),
      sq_nonneg (1630.8 * (b + d) + 1875 * (a + c)), sq_nonneg (a - c - (b - d)), sq_nonneg (a - c + (b - d))]
  · nlinarith [sq_nonneg (a + c), sq_nonneg (b + d), sq_nonneg (a - c), sq_nonneg (b - d),
      sq_nonneg (1630.8 * (b + d) - 1875 * (a + c)), sq_nonneg (a - c - (b - d)), sq_nonneg (a - c + (b - d))]

/-- The points (a, b, 0, 0) with 0 ≤ a, b < 769. -/
def classes : Finset (Fin 4 → ℤ) := (Ico (0 : ℤ) 769 ×ˢ Ico (0 : ℤ) 769).image fun p => ![p.1, p.2, 0, 0]
theorem mem_classes {r : Fin 4 → ℤ} : r ∈ classes ↔ ∃ a b, (0 ≤ a ∧ a < 769) ∧ (0 ≤ b ∧ b < 769) ∧ r = ![a, b, 0, 0] := by
  simp only [classes, mem_image, mem_product, mem_Ico, Prod.exists]
  exact ⟨fun ⟨a, b, h, e⟩ => ⟨a, b, h.1, h.2, e.symm⟩, fun ⟨a, b, h, h', e⟩ => ⟨a, b, ⟨h, h'⟩, e.symm⟩⟩
attribute [local irreducible] classes in
/-- These points hold one point of each coset of the multiples of tp. -/
theorem tiling : Tiling matrix classes := by
  refine ⟨⟨![0, 0, 0, 0], mem_classes.2 ⟨0, 0, by omega, by omega, rfl⟩⟩, fun z => existsUnique_of_exists_of_unique ?_ ?_⟩
  · obtain ⟨A, hA⟩ : ∃ A, A = z 0 + 339 * z 2 - z 3 := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = z 1 + 339 * z 2 - 339 * z 3 := ⟨_, rfl⟩
    refine ⟨(![A % 769, B % 769, 0, 0], ![4 * z 2 - 11 * z 3 + 16 * (A / 769) - 25 * (B / 769),
      4 * z 2 - 4 * z 3 - 9 * (B / 769), -11 * z 2 + 25 * (A / 769), -11 * z 3 + 25 * (A / 769) - 25 * (B / 769)]),
      mem_classes.2 ⟨_, _, by omega, by omega, rfl⟩, ?_⟩
    rw [matrix_apply]
    funext a; fin_cases a <;> simp <;> omega
  · rintro ⟨r, u⟩ ⟨r', u'⟩ ⟨hr, e⟩ ⟨hr', e'⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_classes.1 hr
    obtain ⟨a', b', ha', hb', rfl⟩ := mem_classes.1 hr'
    have h := congrFun (e.symm.trans e')
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [matrix_apply, Pi.add_apply, Matrix.cons_val] at h0 h1 h2 h3
    obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := by omega
    have k : u 0 = u' 0 ∧ u 1 = u' 1 ∧ u 2 = u' 2 ∧ u 3 = u' 3 := ⟨by linarith, by linarith, by linarith, by linarith⟩
    refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i
    exacts [k.1, k.2.1, k.2.2.1, k.2.2.2]
end Graupel.Cosets
