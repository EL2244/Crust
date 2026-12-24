import Refine.MoulinCore.Statement.Readings.Fields
open Common Moulin MoulinMajority.ResharingField
/-! # The rings F[Z]/(Z^d - a) by coefficient -/
noncomputable section
namespace Refine.Moulin.Extension
open Polynomial Finset
variable {F : Type} [Field F] (a : F) (d : ℕ) [NeZero d]

/-- Row c, column s of the matrix of the product with the element whose values are x. -/
def row (x : Fin d → F) (c s : Fin d) : F := (if s ≤ c then 1 else a) * x (c - s)

theorem basis_apply (i : Fin d) : basis a d i = AdjoinRoot.root (X ^ d - C a : F[X]) ^ (i : ℕ) := by
  rw [basis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]; rfl
theorem symm_eq (v : Fin d → F) : (vals a d).symm v = ∑ i, v i • AdjoinRoot.root (X ^ d - C a : F[X]) ^ (i : ℕ) := by
  rw [vals, Module.Basis.equivFun_symm_apply]; simp_rw [basis_apply]
omit [NeZero d] in
theorem root_pow : AdjoinRoot.root (X ^ d - C a : F[X]) ^ d = algebraMap F (Root a d) a := by
  have h := AdjoinRoot.eval₂_root (X ^ d - C a : F[X]); rw [eval₂_sub, eval₂_X_pow, eval₂_C] at h
  rw [AdjoinRoot.algebraMap_eq]; exact sub_eq_zero.1 h
theorem vals_basis (i c : Fin d) : vals a d (basis a d i) c = if i = c then 1 else 0 := by
  simp [vals]
theorem vals_basis_mul (i s c : Fin d) :
    vals a d (basis a d i * basis a d s) c = if i = c - s then (if s ≤ c then 1 else a) else 0 := by
  have hi := i.isLt; have hs := s.isLt; have hc := c.isLt
  have sub : (c - s).val = if s.val ≤ c.val then c.val - s.val else d + c.val - s.val := by
    rw [Fin.val_sub]; split_ifs with h
    · rw [show d - s.val + c.val = d + (c.val - s.val) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [basis_apply, basis_apply, ← pow_add]
  by_cases h : i.val + s.val < d
  · rw [show AdjoinRoot.root (X ^ d - C a : F[X]) ^ (i.val + s.val) = basis a d ⟨_, h⟩ from (basis_apply a d ⟨_, h⟩).symm, vals_basis]
    simp only [Fin.ext_iff, sub, Fin.le_def]
    split_ifs <;> first | rfl | omega
  · have h' : i.val + s.val - d < d := by omega
    rw [show i.val + s.val = d + (i.val + s.val - d) by omega, pow_add, root_pow, ← Algebra.smul_def,
      show AdjoinRoot.root (X ^ d - C a : F[X]) ^ (i.val + s.val - d) = basis a d ⟨_, h'⟩ from (basis_apply a d ⟨_, h'⟩).symm,
      map_smul, Pi.smul_apply, vals_basis]
    simp only [Fin.ext_iff, sub, Fin.le_def, smul_eq_mul]
    split_ifs <;> first | omega | simp
/-- The values of a product, from the matrix of the first factor. -/
theorem vals_mul (x y : Root a d) (c : Fin d) : vals a d (x * y) c = ∑ s, row a d (vals a d x) c s * vals a d y s := by
  conv_lhs => rw [← (basis a d).sum_equivFun x, ← (basis a d).sum_equivFun y, sum_mul_sum]
  simp only [smul_mul_smul_comm, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, vals_basis_mul, smul_eq_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, row, vals]
  split_ifs <;> ring
theorem vals_algebraMap (x : F) (c : Fin d) : vals a d (algebraMap F (Root a d) x) c = if c = 0 then x else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, show (1 : Root a d) = basis a d 0 by rw [basis_apply]; simp, map_smul, Pi.smul_apply, vals_basis]
  simp [eq_comm]
end Refine.Moulin.Extension

namespace Refine.Moulin
open Polynomial MoulinMajority.Check
/-- The game's four fields are such rings. -/
theorem vals4_eq : MoulinMajority.Check.coords = Extension.vals (7 : Fp) 8 := rfl
theorem vals8_eq : MoulinMajority.coordsq = Extension.vals (5 : Fq) 16 := rfl
theorem valsP_eq : valsP = Extension.vals (7 : Fp) 16 := rfl
set_option maxRecDepth 4000 in
theorem valsq_eq : valsq = Extension.vals (5 : Fq) 32 := rfl
end Refine.Moulin
