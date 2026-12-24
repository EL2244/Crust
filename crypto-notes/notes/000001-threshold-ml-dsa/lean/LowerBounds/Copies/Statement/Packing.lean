import Obstacles.Lemmas.Statement
/-! # Silence limits packing

An engine for robust signing packs `k` values on one Shamir polynomial of degree at most `d`. The values sit at the points
`slots`, and each party holds the polynomial's value at its own point. To open the squares of the packed values, parties
send messages that are linear in what they hold and in products of two values of one party, and a linear map reads the
squares from these messages.

Of the `N` parties, `s` are silent, and the others hold the points `live`. With no premise on time the silent parties may
be honest and slow while `f` live parties are corrupt. So the degree, which the engine may choose after the silence began,
must hide the packed values from any `f` live points (`Private`), and the squares must be read from live parties alone.

A step that multiplies an opened value by a held point lies outside, as with Beaver's triples. These read `k` squares from
`d + k` live points, but each triple costs a product of this class first. -/
namespace LowerBounds.Copies
open Finset Polynomial Obstacles.Lemmas
variable {F : Type} [Field F]

/-- The values of the polynomial `p` at the points of `S`. -/
def valuesAt (S : Finset F) (p : F[X]) : S → F := fun x => p.eval x

/-- A linear engine. Each live party holds its point of the packed polynomial and `r` further values: points of other
sharings, and masks. Messages and reader are linear with fixed coefficients, so together they are one linear map `lin` of
all held values plus one linear map `prod` of the products of two values of one party. The further values range over a set
`others` that does not depend on the packed polynomial and holds zero, and they may add `shift` to the opened squares. -/
structure Engine (F : Type) [Field F] (live slots : Finset F) (r : ℕ) where
  lin : (Fin (r + 1) → live → F) →ₗ[F] (slots → F)
  prod : (Fin (r + 1) → Fin (r + 1) → live → F) →ₗ[F] (slots → F)
  others : Set (Fin r → live → F)
  shift : (Fin r → live → F) → slots → F
  zero_mem : 0 ∈ others
  shift_zero : shift 0 = 0

/-- The engine reads the square at each slot, for each polynomial of degree at most `d` and all further values. -/
def Engine.Reads {live slots : Finset F} {r : ℕ} (E : Engine F live slots r) (d : ℕ) : Prop :=
  ∀ p : F[X], p.natDegree ≤ d → ∀ x ∈ E.others,
    let held : Fin (r + 1) → live → F := Fin.cons (valuesAt live p) x
    E.lin held + E.prod (fun j l => held j * held l) = valuesAt slots p ^ 2 + E.shift x

/-- **A square needs twice the degree.** Let `2 ≠ 0` in the field, and let there be a slot, apart from the live points. A
linear engine that reads squares at degree `d` exists exactly if `2 d + 1` parties are live. -/
def SquareNeedsPoints : Prop :=
  ∀ (F : Type) [Field F] (live slots : Finset F) (d : ℕ), (2 : F) ≠ 0 → Disjoint live slots → slots.Nonempty →
    ((∃ (r : ℕ) (E : Engine F live slots r), E.Reads d) ↔ 2 * d + 1 ≤ #live)

/-- The engine reads the product of two packed polynomials. The first further value is the point of the second one. -/
def Engine.ReadsProducts {live slots : Finset F} {r : ℕ} (E : Engine F live slots (r + 1)) (d : ℕ) : Prop :=
  ∀ p q : F[X], p.natDegree ≤ d → q.natDegree ≤ d → ∀ x ∈ E.others,
    let held : Fin (r + 2) → live → F := Fin.cons (valuesAt live p) (Function.update x 0 (valuesAt live q))
    E.lin held + E.prod (fun j l => held j * held l) = valuesAt slots p * valuesAt slots q + E.shift x

/-- **So does a product**, in a field of any characteristic. -/
def ProductNeedsPoints : Prop :=
  ∀ (F : Type) [Field F] (live slots : Finset F) (d r : ℕ) (E : Engine F live slots (r + 1)),
    Disjoint live slots → slots.Nonempty → E.ReadsProducts d → 2 * d + 1 ≤ #live

/-- An engine serves `live` and `slots` against `f` corrupt parties: at some degree, any `f` live points fit every choice of
the packed values, and a linear engine reads the squares. -/
def Serves (live slots : Finset F) (f : ℕ) : Prop :=
  ∃ (d r : ℕ) (E : Engine F live slots r), (∀ C ⊆ live, #C = f → Private C slots d) ∧ E.Reads d

/-- **Silence limits packing.** Beside `s` silent parties of `N`, with secrecy against `f` live ones, an engine serves `k ≥ 1` slots
exactly if `2 k ≤ N - s - 2 f + 1`. At `N = 3 f + 1` and `s = f` this leaves one slot. -/
def SilenceLimitsPacking : Prop :=
  ∀ (F : Type) [Field F] (live slots : Finset F) (N s f : ℕ), (2 : F) ≠ 0 → Disjoint live slots → slots.Nonempty →
    #live + s = N → f ≤ #live →
    (Serves live slots f ↔ 2 * #slots + 2 * f + s ≤ N + 1) ∧ (N = 3 * f + 1 → s = f → Serves live slots f → #slots = 1)

/-- **Below `3 f + 1`.** Let `N ≤ 3 f`, and let `f` parties be silent. An engine that opens squares among the live parties keeps
its values from `g` of them only if `2 g + 1 ≤ N - f`, and then `g < f`: secrecy on a slow network must be cut below `f`. -/
def BelowThreeF : Prop :=
  ∀ (F : Type) [Field F] (live slots : Finset F) (N f g : ℕ), (2 : F) ≠ 0 → Disjoint live slots → slots.Nonempty →
    #live + f = N → N ≤ 3 * f → g ≤ #live → Serves live slots g → 2 * g + 1 ≤ N - f ∧ g < f
end LowerBounds.Copies
