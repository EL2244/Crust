import Moulin.Statement.Field
import Mathlib.Tactic.LinearCombination
/-! # Coordinates of sums and products in the cubic extension -/
noncomputable section
namespace Refine.MoulinUnaided
open _root_.Moulin Polynomial Finset

/-- The class of Y. -/
abbrev Y : F := AdjoinRoot.root _
theorem Y_cube : Y ^ 3 = algebraMap Fp F 7 := by
  have h := AdjoinRoot.eval₂_root (X ^ 3 - C 7 : Fp[X])
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
  exact h
theorem basis_eq (i : Fin 3) : basis i = Y ^ i.val := by
  simp [basis, PowerBasis.coe_basis]
  rfl
theorem symm_eq (v : Fin 3 → Fp) :
    coords.symm v = algebraMap Fp F (v 0) + algebraMap Fp F (v 1) * Y + algebraMap Fp F (v 2) * Y ^ 2 := by
  rw [coords, Module.Basis.equivFun_symm_apply, Fin.sum_univ_three]
  simp [basis_eq, Algebra.smul_def]
theorem coords_basis (i j : Fin 3) : coords (basis i) j = if i = j then 1 else 0 := by
  simp [coords]
theorem coords_algebraMap (t : Fp) : coords (algebraMap Fp F t) = ![t, 0, 0] := by
  rw [← LinearEquiv.eq_symm_apply, symm_eq]; simp
theorem coords_mul_algebraMap (x : F) (t : Fp) (i : Fin 3) : coords (x * algebraMap Fp F t) i = coords x i * t := by
  rw [mul_comm, ← Algebra.smul_def, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
theorem coords_mul (x y : F) : coords (x * y) =
    ![coords x 0 * coords y 0 + 7 * (coords x 1 * coords y 2 + coords x 2 * coords y 1),
      coords x 0 * coords y 1 + coords x 1 * coords y 0 + 7 * (coords x 2 * coords y 2),
      coords x 0 * coords y 2 + coords x 1 * coords y 1 + coords x 2 * coords y 0] := by
  obtain ⟨a, rfl⟩ := coords.symm.surjective x
  obtain ⟨b, rfl⟩ := coords.symm.surjective y
  simp only [LinearEquiv.apply_symm_apply]
  rw [← LinearEquiv.eq_symm_apply]
  simp only [symm_eq, Matrix.cons_val, map_add, map_mul, ← Y_cube]
  ring
end Refine.MoulinUnaided
