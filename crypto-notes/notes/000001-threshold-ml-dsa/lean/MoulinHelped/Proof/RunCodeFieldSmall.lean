import MoulinHelped.Model.MacField
open Moulin MoulinHelped.MacField
noncomputable section
namespace MoulinHelped.Run.Mac
open Finset Polynomial
open Common (q Fq)

def mul4 (a b : Fin 4 → Fp) : Fin 4 → Fp :=
  ![a 0 * b 0 + 7 * (a 1 * b 3 + a 2 * b 2 + a 3 * b 1),
    a 0 * b 1 + a 1 * b 0 + 7 * (a 2 * b 3 + a 3 * b 2),
    a 0 * b 2 + a 1 * b 1 + a 2 * b 0 + 7 * (a 3 * b 3),
    a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0]
def mul8 (a b : Fin 8 → Fq) : Fin 8 → Fq :=
  ![a 0 * b 0 + 5 * (a 1 * b 7 + a 2 * b 6 + a 3 * b 5 + a 4 * b 4 + a 5 * b 3 + a 6 * b 2 + a 7 * b 1),
    a 0 * b 1 + a 1 * b 0 + 5 * (a 2 * b 7 + a 3 * b 6 + a 4 * b 5 + a 5 * b 4 + a 6 * b 3 + a 7 * b 2),
    a 0 * b 2 + a 1 * b 1 + a 2 * b 0 + 5 * (a 3 * b 7 + a 4 * b 6 + a 5 * b 5 + a 6 * b 4 + a 7 * b 3),
    a 0 * b 3 + a 1 * b 2 + a 2 * b 1 + a 3 * b 0 + 5 * (a 4 * b 7 + a 5 * b 6 + a 6 * b 5 + a 7 * b 4),
    a 0 * b 4 + a 1 * b 3 + a 2 * b 2 + a 3 * b 1 + a 4 * b 0 + 5 * (a 5 * b 7 + a 6 * b 6 + a 7 * b 5),
    a 0 * b 5 + a 1 * b 4 + a 2 * b 3 + a 3 * b 2 + a 4 * b 1 + a 5 * b 0 + 5 * (a 6 * b 7 + a 7 * b 6),
    a 0 * b 6 + a 1 * b 5 + a 2 * b 4 + a 3 * b 3 + a 4 * b 2 + a 5 * b 1 + a 6 * b 0 + 5 * (a 7 * b 7),
    a 0 * b 7 + a 1 * b 6 + a 2 * b 5 + a 3 * b 4 + a 4 * b 3 + a 5 * b 2 + a 6 * b 1 + a 7 * b 0]

theorem basis4_apply (i : Fin 4) : basisK i = AdjoinRoot.root (X ^ 4 - C 7 : Fp[X]) ^ (i : ℕ) := by
  rw [basisK, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]; rfl
theorem elem4_eq (a : Fin 4 → Fp) : ofCoords a = ∑ i, a i • AdjoinRoot.root (X ^ 4 - C 7 : Fp[X]) ^ (i : ℕ) := by
  rw [show ofCoords a = basisK.equivFun.symm a from rfl, Module.Basis.equivFun_symm_apply]; simp_rw [basis4_apply]
theorem root4 : AdjoinRoot.root (X ^ 4 - C 7 : Fp[X]) ^ 4 = 7 := by
  have h := AdjoinRoot.eval₂_root (X ^ 4 - C 7 : Fp[X]); rw [eval₂_sub, eval₂_X_pow, eval₂_C] at h
  have h7 : (AdjoinRoot.of (X ^ 4 - C 7 : Fp[X])) 7 = 7 := map_ofNat _ 7
  rw [h7] at h
  linear_combination h

theorem elem4_mul (a b : Fin 4 → Fp) : ofCoords a * ofCoords b = ofCoords (mul4 a b) := by
  set α := AdjoinRoot.root (X ^ 4 - C 7 : Fp[X])
  have h2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [h2, h3, elem4_eq, Fin.sum_univ_four, mul4, Algebra.smul_def, map_add, map_mul, map_ofNat, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
  linear_combination ((algebraMap Fp K (a 1) * algebraMap Fp K (b 3) + algebraMap Fp K (a 2) * algebraMap Fp K (b 2) + algebraMap Fp K (a 3) * algebraMap Fp K (b 1)) +
    (algebraMap Fp K (a 2) * algebraMap Fp K (b 3) + algebraMap Fp K (a 3) * algebraMap Fp K (b 2)) * α +
    (algebraMap Fp K (a 3) * algebraMap Fp K (b 3)) * α ^ 2) * root4
theorem vals4_mul (x y : K) : MacField.coords (x * y) = mul4 (MacField.coords x) (MacField.coords y) := by
  rw [← MacField.coords.apply_symm_apply (mul4 _ _), ← elem4_mul]; simp [ofCoords]

theorem elem8_eq (a : Fin 8 → Fq) : coordsq.symm a = ∑ i, a i • AdjoinRoot.root (X ^ 8 - C 5 : Fq[X]) ^ (i : ℕ) := by
  rw [coordsq, Module.Basis.equivFun_symm_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]; rfl
theorem root8 : AdjoinRoot.root (X ^ 8 - C 5 : Fq[X]) ^ 8 = 5 := by
  have h := AdjoinRoot.eval₂_root (X ^ 8 - C 5 : Fq[X]); rw [eval₂_sub, eval₂_X_pow, eval₂_C] at h
  have h5 : (AdjoinRoot.of (X ^ 8 - C 5 : Fq[X])) 5 = 5 := map_ofNat _ 5
  rw [h5] at h
  linear_combination h
theorem elem8_mul (a b : Fin 8 → Fq) : coordsq.symm a * coordsq.symm b = coordsq.symm (mul8 a b) := by
  set α := AdjoinRoot.root (X ^ 8 - C 5 : Fq[X])
  have h2 : ((2 : Fin 8) : ℕ) = 2 := rfl
  have h3 : ((3 : Fin 8) : ℕ) = 3 := rfl
  have h4 : ((4 : Fin 8) : ℕ) = 4 := rfl
  have h5 : ((5 : Fin 8) : ℕ) = 5 := rfl
  have h6 : ((6 : Fin 8) : ℕ) = 6 := rfl
  have h7 : ((7 : Fin 8) : ℕ) = 7 := rfl
  simp only [h2, h3, h4, h5, h6, h7, elem8_eq, Fin.sum_univ_eight, mul8, Algebra.smul_def, map_add, map_mul, map_ofNat,
    Fin.isValue, Matrix.cons_val, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
  linear_combination ((algebraMap Fq Kq (a 1) * algebraMap Fq Kq (b 7) + algebraMap Fq Kq (a 2) * algebraMap Fq Kq (b 6) + algebraMap Fq Kq (a 3) * algebraMap Fq Kq (b 5) + algebraMap Fq Kq (a 4) * algebraMap Fq Kq (b 4) + algebraMap Fq Kq (a 5) * algebraMap Fq Kq (b 3) + algebraMap Fq Kq (a 6) * algebraMap Fq Kq (b 2) + algebraMap Fq Kq (a 7) * algebraMap Fq Kq (b 1)) +
    (algebraMap Fq Kq (a 2) * algebraMap Fq Kq (b 7) + algebraMap Fq Kq (a 3) * algebraMap Fq Kq (b 6) + algebraMap Fq Kq (a 4) * algebraMap Fq Kq (b 5) + algebraMap Fq Kq (a 5) * algebraMap Fq Kq (b 4) + algebraMap Fq Kq (a 6) * algebraMap Fq Kq (b 3) + algebraMap Fq Kq (a 7) * algebraMap Fq Kq (b 2)) * α +
    (algebraMap Fq Kq (a 3) * algebraMap Fq Kq (b 7) + algebraMap Fq Kq (a 4) * algebraMap Fq Kq (b 6) + algebraMap Fq Kq (a 5) * algebraMap Fq Kq (b 5) + algebraMap Fq Kq (a 6) * algebraMap Fq Kq (b 4) + algebraMap Fq Kq (a 7) * algebraMap Fq Kq (b 3)) * α ^ 2 +
    (algebraMap Fq Kq (a 4) * algebraMap Fq Kq (b 7) + algebraMap Fq Kq (a 5) * algebraMap Fq Kq (b 6) + algebraMap Fq Kq (a 6) * algebraMap Fq Kq (b 5) + algebraMap Fq Kq (a 7) * algebraMap Fq Kq (b 4)) * α ^ 3 +
    (algebraMap Fq Kq (a 5) * algebraMap Fq Kq (b 7) + algebraMap Fq Kq (a 6) * algebraMap Fq Kq (b 6) + algebraMap Fq Kq (a 7) * algebraMap Fq Kq (b 5)) * α ^ 4 +
    (algebraMap Fq Kq (a 6) * algebraMap Fq Kq (b 7) + algebraMap Fq Kq (a 7) * algebraMap Fq Kq (b 6)) * α ^ 5 +
    (algebraMap Fq Kq (a 7) * algebraMap Fq Kq (b 7)) * α ^ 6) * root8
theorem vals8_mul (x y : Kq) : coordsq (x * y) = mul8 (coordsq x) (coordsq y) := by
  rw [← coordsq.apply_symm_apply (mul8 _ _), ← elem8_mul]; simp
end MoulinHelped.Run.Mac
