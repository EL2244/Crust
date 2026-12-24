import MoulinMajority.Model.Field
/-! # The fields of the MACs of the fast phase, of degree 4 over F_P and of degree 8 over F_q -/
open Moulin MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.MacField
open Classical Finset Polynomial
open Common (q Fq)
open Moulin.Engine (nth)

instance : Fact (Irreducible (X ^ 4 - C 7 : Fp[X])) :=
  ⟨two_pow_irreducible no_root 1⟩
instance : Fact (Irreducible (X ^ 8 - C 5 : Fq[X])) := ⟨two_pow_irreducible no_root5 2⟩
/-- The field F_P[Z]/(Z^4 - 7). -/
abbrev K := AdjoinRoot (X ^ 4 - C 7 : Fp[X])
/-- The basis 1, Z, Z^2, Z^3. -/
def basisK : Module.Basis (Fin 4) Fp K :=
  (AdjoinRoot.powerBasis' (monic_X_pow_sub_C (7 : Fp) four_ne_zero)).basis.reindex (finCongr natDegree_X_pow_sub_C)
/-- The four coordinates of an element. -/
def coords : K ≃ₗ[Fp] (Fin 4 → Fp) := basisK.equivFun
/-- The element with four given coordinates. -/
abbrev ofCoords : (Fin 4 → Fp) ≃ₗ[Fp] K := coords.symm
instance fintype4 : Fintype K := .ofEquiv _ ofCoords.toEquiv
/-- The field F_q[Z]/(Z^8 - 5). -/
abbrev Kq := AdjoinRoot (X ^ 8 - C 5 : Fq[X])
/-- The eight coordinates of an element, the coefficient of Z^0 first. -/
def coordsq : Kq ≃ₗ[Fq] (Fin 8 → Fq) := ((AdjoinRoot.powerBasis' (monic_X_pow_sub_C (5 : Fq) (by decide : 8 ≠ 0))).basis.reindex
  (finCongr natDegree_X_pow_sub_C)).equivFun
instance fintype8 : Fintype Kq := .ofEquiv _ coordsq.symm.toEquiv
/-- The first four values mod P and the first eight values mod q, as an element of each field. -/
def wide (v : Vals) : K × Kq := (ofCoords fun c => (v c).1, coordsq.symm fun c => (v c).2)
/-- The values of an element of each field. -/
def narrow (x : K × Kq) : Vals := fun i => (nth (coords x.1) i, nth (coordsq x.2) i)
/-- Element number k of a vector, in each field. -/
def element (v : Vals) (k : ℕ) : K × Kq := wide (skip (4 * k, 8 * k) v)
/-- Elements of both fields laid out by coefficient. -/
def byCoef (n : ℕ × ℕ) (x : ℕ → K × Kq) : Vals :=
  cut (4 * n.1, 8 * n.2) fun k => (nth (coords (x (k % n.1)).1) (k / n.1), nth (coordsq (x (k % n.2)).2) (k / n.2))
end MoulinHelped.MacField
