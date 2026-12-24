import Mathlib
/-! Linear clauses: coefficient comparison in a (= X). The right
sides are the premises of the accepted-records predicate Acc. R = ring of position fingerprints (K[eta]); views arbitrary. -/
open Polynomial Finset
namespace InheritedNames.LinearListClauses
variable {R : Type*} [CommRing R]
noncomputable def P (n : ℕ) (L : ℕ → R) : R[X] := ∑ t ∈ range n, C (L t) * X ^ t
def Fits (n : ℕ) (O : ℕ → R) : Prop := ∀ i, n ≤ i → O i = 0
lemma cP {n} {L : ℕ → R} (h : Fits n L) (i) : (P n L).coeff i = L i := by
  simp [P, coeff_X_pow]; exact fun a => (h i a).symm
variable {n : ℕ} {O L Q : ℕ → R}

theorem concat (hO : Fits n O) (hL : Fits n L) (hQ : Fits n Q) (m) :
    P n O = P n L + X ^ m * P n Q ↔ ∀ i, O i = L i + if m ≤ i then Q (i - m) else 0 := by
  simp only [Polynomial.ext_iff, coeff_add, coeff_X_pow_mul', cP hO, cP hL, cP hQ]
lemma fits_ite (hL : Fits n L) (c : ℕ → Prop) [DecidablePred c] : Fits n fun t => if c t then L t else 0 :=
  fun i h => by simp [hL i h]
theorem cutL (hO : Fits n O) (hL : Fits n L) (p) :
    P n O = P n (fun t => if t < p then L t else 0) ↔ ∀ i, O i = if i < p then L i else 0 := by
  simp only [Polynomial.ext_iff, cP hO, cP (fits_ite hL _)]
theorem cutR (hO : Fits n O) (hL : Fits n L) (p) :
    X ^ p * P n O = P n (fun t => if p ≤ t then L t else 0) ↔ ∀ i, O i = L (p + i) := by
  simp only [Polynomial.ext_iff, coeff_X_pow_mul', cP hO, cP (fits_ite hL _)]
  refine ⟨fun h i => by simpa using h (p+i), fun h i => ?_⟩
  split_ifs with a
  · rw [h, Nat.add_sub_cancel' a]
  · rfl
/-- Concat read backwards is unsound. O=(x,y), Q=(z), z ≠ y: L=(x, y-z) passes, with the
flags of a list of size 1. Positions are (payload, flag). -/
theorem concat_backwards_ambiguous : ∃ O Q L : ℕ → ℤ × ℤ, Fits 2 O ∧ Fits 2 Q ∧ Fits 2 L ∧
    P 2 O = P 2 L + X ^ 1 * P 2 Q ∧ (∀ i, (L i).2 = if i < 1 then 1 else 0) ∧
    O 1 = (2,1) ∧ Q 0 = (3,1) := by
  have a : Fits 2 (fun i => if i = 0 then ((1,1):ℤ×ℤ) else if i = 1 then (2,1) else 0) :=
    fun i h => by beta_reduce; rw [if_neg (by omega), if_neg (by omega)]
  have b : Fits 2 (fun i => if i = 0 then ((3,1):ℤ×ℤ) else 0) := fun i h => by beta_reduce; rw [if_neg (by omega)]
  have c : Fits 2 (fun i => if i = 0 then ((1,1):ℤ×ℤ) else if i = 1 then (-1,0) else 0) :=
    fun i h => by beta_reduce; rw [if_neg (by omega), if_neg (by omega)]
  refine ⟨_, _, _, a, b, c, (concat a c b 1).mpr fun i => ?_, fun i => ?_, rfl, rfl⟩ <;>
  rcases i with _ | _ | i <;> simp
#print axioms concat
#print axioms cutL
#print axioms cutR
#print axioms concat_backwards_ambiguous
end InheritedNames.LinearListClauses
