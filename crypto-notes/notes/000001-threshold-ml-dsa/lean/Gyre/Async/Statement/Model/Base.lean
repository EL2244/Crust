import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Data.List.GetD
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic
/-! # Lagrange weights and fault flags

The modules under `Gyre.Async.Statement` model Gyre, a threshold ML-DSA-65 signer in which nothing aborts, run
asynchronously with an honest majority. They follow specs/gyre-async.md. They cite its rules by id,
such as rule R4 or rule D13, and the byte layouts of specs/gyre-async-bytes.md as bytes A1 to A13. They also cite the premises Few and Exact of the rules. (U)
is unforgeability and (N) is no false blame, Theorems 1 and 3 of proofs/gyre-async.md.

Each committee has its own size N, threshold T and count f. The code names are `n`, `t` and `f`. Position j has the
number j, from 1 to N.

This module defines the Lagrange arithmetic that the model uses: inverses of small numbers, Lagrange weights,
interpolation and polynomial coefficients. The model works over any commutative ring in which the numbers 1 to N have
inverses.

The module also defines fault flags. Each flag switches one rule off. The theorems take all flags off (`Faults.none`).
The controls turn one flag on to show what fails without that rule, and the simulators run a join with the flag `joinAnyShare` on. -/

namespace Gyre.Async

/-- Inverses of the numbers 1 to `N` in the ring `R`. The Lagrange weights need nothing more. -/
structure Nodes (R : Type) [CommRing R] where
  /-- The largest number whose inverse the structure supplies. -/
  N : ℕ
  /-- The inverse of each number k from 1 to `N`. Its values at other numbers carry no meaning. -/
  inv : ℕ → R
  inv_spec : ∀ k, 1 ≤ k → k ≤ N → (k : R) * inv k = 1

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

/-- The inverse of a − b for distinct numbers a and b up to `N`. It uses `inv (a - b)` when b ≤ a, and `- inv (b - a)`
otherwise. -/
def Nodes.invDiff (I : Nodes R) (a b : ℕ) : R := if b ≤ a then I.inv (a - b) else - I.inv (b - a)

/-- The value at x of the Lagrange basis polynomial of the number m among the numbers in `nodes`. This value is the
product of (x − l)/(m − l) over the other numbers l in `nodes`. With x = 0 it is the Lagrange weight at 0. This
reading needs distinct numbers up to `N`. -/
def Nodes.w (I : Nodes R) (nodes : List ℕ) (m x : ℕ) : R :=
  ((nodes.filter fun l => decide (l ≠ m)).map fun l : ℕ => ((x : R) - (l : R)) * I.invDiff m l).prod

/-- The value at x of the polynomial whose degree is below the length of `nodes` and whose value at each number m in
`nodes` is v m. This reading needs distinct numbers up to `N`. -/
def Nodes.interp (I : Nodes R) (nodes : List ℕ) (v : ℕ → V) (x : ℕ) : V :=
  (nodes.map fun m => I.w nodes m x • v m).sum

/-- The coefficient of X^g in the product of X − l over the list. -/
def linProd : List R → ℕ → R
  | [], g => if g = 0 then 1 else 0
  | l :: ls, g => (if g = 0 then 0 else linProd ls (g - 1)) - l * linProd ls g

/-- The coefficient of X^g in the polynomial whose degree is below the length of `nodes` and whose value at each number m
in `nodes` is v m. This reading needs distinct numbers up to `N`. -/
def Nodes.coeff (I : Nodes R) (nodes : List ℕ) (v : ℕ → V) (g : ℕ) : V :=
  (nodes.map fun m => let ls := nodes.filter fun l => decide (l ≠ m)
    (linProd (ls.map fun l : ℕ => (l : R)) g * (ls.map (I.invDiff m)).prod) • v m).sum

/-- The function F gives the values, at the natural numbers, of a polynomial of degree at most d with coefficients in V. -/
def IsPoly (R : Type) [CommRing R] [Module R V] (d : ℕ) (F : ℕ → V) : Prop :=
  ∃ a : ℕ → V, ∀ x : ℕ, F x = ∑ k ∈ Finset.range (d + 1), ((x : R) ^ k) • a k

/-- A fault flag, given by its number. Each flag removes or loosens one rule of specs/gyre-async.md. -/
structure Flag where
  n : Nat
  deriving DecidableEq

/-- A choice of fault flags: the flags that are on. -/
abbrev Faults := Flag → Bool

/-- The protocol itself, with every flag off. The theorems use this choice. -/
def Faults.none : Faults := fun _ => false

/-- The choice in which only the flag g is on. The controls use this choice, and the simulators at `joinAnyShare`. -/
def Faults.only (g : Flag) : Faults := fun x => decide (x = g)

end Gyre.Async
