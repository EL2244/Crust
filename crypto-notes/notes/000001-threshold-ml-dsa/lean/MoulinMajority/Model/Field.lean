import MoulinMajority.Model.Irreducible
/-! # Values in both fields, interpolation and degree tests

The protocol works mod the 44-bit prime P and mod q side by side. So a value is a pair, and a vector gives such a pair
at each place. A vector that holds values of one modulus has 0 in the other half. Challenges mod q are drawn from Kq =
F_q[Z]/(Z^16 - 5). -/
open Moulin MoulinMajority.Check
noncomputable section
namespace MoulinMajority
open Classical Finset Polynomial
open Common (q Fq)
open Moulin.Engine (nth)
variable {ι V : Type}

instance : Fact (Irreducible (X ^ 16 - C 5 : Fq[X])) := ⟨five_irreducible⟩
/-- The field F_q[Z]/(Z^16 - 5). -/
abbrev Kq := AdjoinRoot (X ^ 16 - C 5 : Fq[X])
/-- The sixteen coordinates of an element of Kq. -/
def coordsq : Kq ≃ₗ[Fq] (Fin 16 → Fq) := ((AdjoinRoot.powerBasis' (monic_X_pow_sub_C (5 : Fq) (by decide : 16 ≠ 0))).basis.reindex
  (finCongr natDegree_X_pow_sub_C)).equivFun
instance instFintypeF8 : Fintype Kq := .ofEquiv _ coordsq.symm.toEquiv

/-- A value mod P beside a value mod q. -/
abbrev Twin := Fp × Fq
/-- A vector of such pairs. -/
abbrev Vals := ℕ → Twin
/-- A vector of values mod P, with 0 mod q. -/
def ofP (x : ℕ → Fp) : Vals := fun i => (x i, 0)
/-- A vector of values mod q, with 0 mod P. -/
def ofQ (x : ℕ → Fq) : Vals := fun i => (0, x i)
/-- The first n.1 values mod P and the first n.2 values mod q, and 0 after them. -/
def cut (n : ℕ × ℕ) (v : Vals) : Vals := fun i => (if i < n.1 then (v i).1 else 0, if i < n.2 then (v i).2 else 0)
/-- What follows the first n.1 values mod P and the first n.2 values mod q. -/
def skip (n : ℕ × ℕ) (v : Vals) : Vals := fun i => ((v (n.1 + i)).1, (v (n.2 + i)).2)
/-- The first n values of x, followed by y. -/
def cat (n : ℕ × ℕ) (x y : Vals) : Vals :=
  fun i => (if i < n.1 then (x i).1 else (y (i - n.1)).1, if i < n.2 then (x i).2 else (y (i - n.2)).2)
/-- The first eight values mod P as an element of Kp, and the first sixteen values mod q as an element of Kq. -/
def wide (v : Vals) : Kp × Kq := (ofCoords fun c => (v c).1, coordsq.symm fun c => (v c).2)
/-- The coordinates of an element of Kp and of one of Kq. -/
def narrow (x : Kp × Kq) : Vals := fun i => (nth (Check.coords x.1) i, nth (coordsq x.2) i)
/-- The random combination that tests many sharings at once. The vector v holds n values and then a blinding value, and
value number k, counted from 1, weighs r^k. -/
def fitSum (n : ℕ × ℕ) (r : Kp × Kq) (v : Vals) : Vals := narrow (wide (skip n v) +
  (∑ k ∈ range n.1, (v k).1 • r.1 ^ (k + 1), ∑ k ∈ range n.2, (v k).2 • r.2 ^ (k + 1)))

namespace ResharingField
instance : Fact (Irreducible (X ^ 16 - C 7 : Fp[X])) :=
  ⟨two_pow_irreducible no_root 3⟩
instance : Fact (Irreducible (X ^ 32 - C 5 : Fq[X])) := ⟨two_pow_irreducible no_root5 4⟩
/-- The fields of the coin of a resharing, of degree 16 over the field of P elements and of degree 32 over the field of q
elements. -/
abbrev KP := AdjoinRoot (X ^ 16 - C 7 : Fp[X])
/-- The field of degree 32 over the integers mod q. -/
abbrev Kq := AdjoinRoot (X ^ 32 - C 5 : Fq[X])
/-- The 16 coefficients of an element of the larger field mod P. -/
def valsP : KP ≃ₗ[Fp] (Fin 16 → Fp) := ((AdjoinRoot.powerBasis' (monic_X_pow_sub_C (7 : Fp) (by decide : 16 ≠ 0))).basis.reindex
  (finCongr natDegree_X_pow_sub_C)).equivFun
set_option maxRecDepth 4000 in
/-- The 32 coefficients of an element of the larger field mod q. -/
def valsq : Kq ≃ₗ[Fq] (Fin 32 → Fq) := ((AdjoinRoot.powerBasis' (monic_X_pow_sub_C (5 : Fq) (by decide : 32 ≠ 0))).basis.reindex
  (finCongr natDegree_X_pow_sub_C)).equivFun
instance fintypeP : Fintype KP := .ofEquiv _ valsP.symm.toEquiv
instance fintypeq : Fintype Kq := .ofEquiv _ valsq.symm.toEquiv
/-- An element of each of the two fields, from the first 16 values modulo P and the first 32 modulo q. -/
def wide (v : Vals) : KP × Kq := (valsP.symm fun c => (v c).1, valsq.symm fun c => (v c).2)
/-- The values of an element of each field. -/
def narrow (x : KP × Kq) : Vals := fun i => (nth (valsP x.1) i, nth (valsq x.2) i)
/-- The sum of n values under the powers of the coin, plus the blind that follows them, in each field. -/
def fitSum (n : ℕ × ℕ) (r : KP × Kq) (v : Vals) : Vals := narrow (wide (skip n v) +
  (∑ k ∈ range n.1, (v k).1 • r.1 ^ (k + 1), ∑ k ∈ range n.2, (v k).2 • r.2 ^ (k + 1)))
end ResharingField

variable [AddCommGroup V] [Module Twin V] (x : ι → ℕ)
/-- The Lagrange weight at e of the point x a among the points x b, for b in s, in both fields. -/
def weight (s : Finset ι) (a : ι) (e : ℕ) : Twin := ∏ b ∈ s.erase a, ((e : Twin) - x b) * ((x a : Twin) - x b)⁻¹
/-- The value at e of the polynomial of degree below the size of s that takes the value v a at the point x a. -/
def through (s : Finset ι) (v : ι → V) (e : ℕ) : V := ∑ a ∈ s, weight x s a e • v a
/-- The value at e of the polynomial with the coefficients c 0 to c f. -/
def curve (f : ℕ) (c : ℕ → V) (e : ℕ) : V := ∑ k ∈ range (f + 1), (e : Twin) ^ k • c k
/-- The entries l of the parties s fit if they lie on one polynomial of degree at most f. This gives its coefficients, if there is one. With more than f entries they are unique up to degree f, and
interpolation finds them. -/
def fit (s : Finset ι) (f : ℕ) (l : ι → V) : Option (ℕ → V) :=
  if h : ∃ c, ∀ j ∈ s, l j = curve f c (x j) then some h.choose else none
end MoulinMajority
