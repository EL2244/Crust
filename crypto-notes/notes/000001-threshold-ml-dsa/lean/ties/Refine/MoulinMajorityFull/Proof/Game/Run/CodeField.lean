import Refine.MoulinMajorityFull.Proof.Game.Field
open Moulin MoulinMajority.Check MoulinMajority.ResharingField
noncomputable section
namespace MoulinMajority.Run
open Finset Polynomial
open Common (q Fq)

def folded' {F : Type} [CommRing F] {n : ℕ} (a : F) (x y : Fin n → F) (k : Fin n) : F :=
  ∑ i, x i * if i ≤ k then y (k - i) else a * y (k - i)
theorem sum_mul_sum_pow' {F K : Type} [CommRing F] [CommRing K] [Algebra F K] {n : ℕ} [NeZero n] {a : F} {α : K} (h : α ^ n = algebraMap F K a)
    (x y : Fin n → F) : (∑ i, x i • α ^ (i : ℕ)) * (∑ j, y j • α ^ (j : ℕ)) = ∑ k, folded' a x y k • α ^ (k : ℕ) := by
  simp only [folded', sum_smul]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, ← (Equiv.subRight i).sum_comp]
  refine sum_congr rfl fun k _ => ?_
  have hi := i.2; have hk := k.2
  rw [Equiv.subRight_apply, smul_mul_smul_comm, ← pow_add]
  split_ifs with e
  · rw [Fin.coe_sub_iff_le.2 e, Nat.add_sub_cancel' e]
  · rw [Fin.coe_sub_iff_lt.2 (not_le.1 e), show i.val + (n + k.val - i.val) = n + k.val by omega, pow_add, h, ← Algebra.smul_def, smul_smul]
    congr 1; ring
section
variable {F : Type} [Field F] {n : ℕ} (a : F) (hn : n ≠ 0)
theorem elem_eq' (x : Fin n → F) : ((AdjoinRoot.powerBasis' (monic_X_pow_sub_C a hn)).basis.reindex
    (finCongr natDegree_X_pow_sub_C)).equivFun.symm x = ∑ i, x i • AdjoinRoot.root (X ^ n - C a : F[X]) ^ (i : ℕ) := by
  rw [Module.Basis.equivFun_symm_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]; rfl
theorem root_pow' : AdjoinRoot.root (X ^ n - C a : F[X]) ^ n = algebraMap F _ a := by
  have h := AdjoinRoot.eval₂_root (X ^ n - C a : F[X]); rw [eval₂_sub, eval₂_X_pow, eval₂_C] at h
  exact sub_eq_zero.1 h
theorem vals_mul' (x y : AdjoinRoot (X ^ n - C a : F[X])) : let e := ((AdjoinRoot.powerBasis' (monic_X_pow_sub_C a hn)).basis.reindex
    (finCongr natDegree_X_pow_sub_C)).equivFun; e (x * y) = folded' a (e x) (e y) := by
  intro e
  have : NeZero n := ⟨hn⟩
  rw [← e.apply_symm_apply (folded' a (e x) (e y)), elem_eq' a hn, ← sum_mul_sum_pow' (root_pow' a), ← elem_eq' a hn, ← elem_eq' a hn,
    e.symm_apply_apply, e.symm_apply_apply]
theorem vals_map' [NeZero n] (z : F) (k : Fin n) : ((AdjoinRoot.powerBasis' (monic_X_pow_sub_C a hn)).basis.reindex
    (finCongr natDegree_X_pow_sub_C)).equivFun (algebraMap F _ z) k = if k = 0 then z else 0 := by
  have e := elem_eq' a hn (Pi.single 0 z)
  rw [sum_eq_single 0 (fun i _ e => by rw [Pi.single_eq_of_ne e, zero_smul]) (by simp), Pi.single_eq_same, Fin.val_zero, pow_zero,
    ← Algebra.algebraMap_eq_smul_one] at e
  rw [← e, LinearEquiv.apply_symm_apply, Pi.single_apply]
end
abbrev mul4' (a b : Fin 8 → Fp) : Fin 8 → Fp := folded' 7 a b
abbrev mul8' (a b : Fin 16 → Fq) : Fin 16 → Fq := folded' 5 a b
theorem elem4_eq (a : Fin 8 → Fp) : ofCoords a = ∑ i, a i • AdjoinRoot.root (X ^ 8 - C 7 : Fp[X]) ^ (i : ℕ) := elem_eq' 7 (by decide) a
theorem vals4_mul' (x y : Kp) : Check.coords (x * y) = mul4' (Check.coords x) (Check.coords y) := vals_mul' 7 (by decide) x y
theorem elem4_mul (a b : Fin 8 → Fp) : ofCoords a * ofCoords b = ofCoords (mul4' a b) := Check.coords.injective (by simp [vals4_mul', ofCoords])
theorem vals8_mul' (x y : Kq) : coordsq (x * y) = mul8' (coordsq x) (coordsq y) := vals_mul' 5 (by decide) x y
theorem valsP_mul' (x y : KP) : valsP (x * y) = folded' 7 (valsP x) (valsP y) := vals_mul' 7 (by decide) x y
set_option maxRecDepth 4000 in
theorem valsq_mul' (x y : ResharingField.Kq) : valsq (x * y) = folded' 5 (valsq x) (valsq y) := vals_mul' 5 (by decide) x y
end MoulinMajority.Run
