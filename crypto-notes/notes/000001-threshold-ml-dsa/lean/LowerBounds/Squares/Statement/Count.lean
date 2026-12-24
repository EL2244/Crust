import Mathlib

/-!
# Opened squares leave few nonces

An MPC engine keeps secret *cells*, values in a prime field `F`, and shows (opens) some values while it builds a
nonce. Opening the square `a ^ 2` of a cell `a` shows `a ^ 2` and hides only the sign of `a`: this is how
such engines draw secret random signs. The count needs no distribution of the cells. Other shown values are hidden by a fresh *mask*, or are fixed by the squared
cells (a public coin, a product of squared cells).

This file states the count of the bound on squares: if the shown values pin the nonce to finitely many values over
an infinite field that contains `F` (its algebraic closure, say), then they pin it to at most `2 ^ m` values, where
`m` is the number of squared cells. The nonce is a vector of polynomials in the cells. Its coefficients may depend
on the shown values, since they are fixed once those are known.
-/

noncomputable section

namespace LowerBounds.Squares

open MvPolynomial

/-- A shown value: a polynomial in the cells and the value that the engine opened for it. -/
structure Shown (F Cell : Type*) [CommSemiring F] where
  /-- The polynomial in the cells. -/
  poly : MvPolynomial Cell F
  /-- The value that was opened. -/
  value : F

variable {F Cell : Type*} [Field F]

/-- The cells `x`, with values in a field `K` that contains `F`, agree with every shown value in the list `L`. -/
def Solves {K : Type*} [Field K] [Algebra F K] (L : List (Shown F Cell)) (x : Cell → K) : Prop :=
  ∀ e ∈ L, aeval x e.poly = algebraMap F K e.value

/-- The nonce `y` (a vector of polynomials in the cells) at the cells `x`. -/
def nonceAt {K : Type*} [Field K] [Algebra F K] {n : ℕ} (y : Fin n → MvPolynomial Cell F) (x : Cell → K) :
    Fin n → K :=
  fun i => aeval x (y i)

/-- The nonces that fit the shown list `L`, with cells in the field `K`. -/
def nonces (K : Type*) [Field K] [Algebra F K] (L : List (Shown F Cell)) {n : ℕ}
    (y : Fin n → MvPolynomial Cell F) : Set (Fin n → K) :=
  {p | ∃ x : Cell → K, Solves L x ∧ p = nonceAt y x}

/-- The shown list `L`, newest entry first, is built from three kinds of entry. The *roots* `R` are the cells whose
squares are shown. Solutions are taken in the field `K`.
* `square`: the square of a root.
* `masked`: the value `c * u + g` with `c ≠ 0`, where the mask `u` is a cell that is no root, is not in `g`, and is
  in no earlier entry. Such a value can take any value whatever the other cells are, so it hides them.
* `fixed`: a value on which any two solutions of the earlier entries with the same roots agree. -/
inductive Triangular (K : Type*) [Field K] [Algebra F K] (R : Set Cell) : List (Shown F Cell) → Prop
  | nil : Triangular K R []
  | square {L : List (Shown F Cell)} (a : Cell) (v : F) :
      Triangular K R L → a ∈ R → Triangular K R (⟨X a ^ 2, v⟩ :: L)
  | masked {L : List (Shown F Cell)} (u : Cell) (c : F) (g : MvPolynomial Cell F) (v : F) :
      Triangular K R L → c ≠ 0 → u ∉ R → u ∉ g.vars → (∀ e ∈ L, u ∉ e.poly.vars) →
      Triangular K R (⟨MvPolynomial.C c * X u + g, v⟩ :: L)
  | fixed {L : List (Shown F Cell)} (e : Shown F Cell) :
      Triangular K R L →
      (∀ x x' : Cell → K, Solves L x → Solves L x' → (∀ a ∈ R, x a = x' a) →
        aeval x e.poly = aeval x' e.poly) →
      Triangular K R (e :: L)

/-- **The count.** Let the shown list be triangular with roots `R`, and let every root's square be shown. If the
shown values leave finitely many nonces with cells in an infinite field `K` that contains `F`, then they leave at most
`2 ^ |R|` nonces with cells in `K`, and as many with cells in `F`. -/
def CountClaim : Prop :=
  ∀ (F K Cell : Type) [Field F] [Field K] [Algebra F K] [Infinite K] (R : Finset Cell)
    (L : List (Shown F Cell)) (n : ℕ) (y : Fin n → MvPolynomial Cell F),
    Triangular K (R : Set Cell) L →
    (∀ a ∈ R, ∃ v : F, (⟨X a ^ 2, v⟩ : Shown F Cell) ∈ L) →
    (nonces K L y).Finite →
    (nonces K L y).ncard ≤ 2 ^ R.card ∧ (nonces F L y).Finite ∧ (nonces F L y).ncard ≤ 2 ^ R.card

end LowerBounds.Squares

end
