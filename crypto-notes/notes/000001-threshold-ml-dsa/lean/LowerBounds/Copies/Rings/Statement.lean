import Mathlib
/-! # Silence limits packing over rings

`Copies.Statement.Packing` reads squares in a field where 2 is not 0. Engines for bits and for integers modulo `2^n` multiply in
a field of characteristic 2 or in a Galois ring. They may keep the values of a slot in a subgroup `V`, the image of some lanes,
and read a product through an additive map `out`. Here the points lie in any commutative ring, with differences that are units,
and messages and reader need only be additive. A step that multiplies an opened value by a held point stays outside. -/
namespace LowerBounds.Copies.Rings
open Finset Polynomial
variable {R M : Type} [CommRing R] [AddCommGroup M]

/-- Live points and slots are different points, and all their differences are units. -/
def Apart (live slots : Finset R) : Prop :=
  Disjoint live slots ∧ (live ∪ slots : Set R).Pairwise fun x y => IsUnit (x - y)

/-- The values of the polynomial `p` at the points of `S`. -/
def valuesAt (S : Finset R) (p : R[X]) : S → R := fun x => p.eval x

/-- A wire: a polynomial of degree at most `d` whose values at the slots lie in `V`. -/
def Wire (V : AddSubgroup R) (slots : Finset R) (d : ℕ) (p : R[X]) : Prop := p.natDegree ≤ d ∧ ∀ a ∈ slots, p.eval a ∈ V

/-- The points of a wire at `corrupt` fit every choice of values in `V` at the slots. -/
def Private (V : AddSubgroup R) (corrupt slots : Finset R) (d : ℕ) : Prop :=
  ∀ (p : R[X]) (s : R → R), Wire V slots d p → (∀ a ∈ slots, s a ∈ V) →
    ∃ q : R[X], q.natDegree ≤ d ∧ (∀ x ∈ corrupt, q.eval x = p.eval x) ∧ ∀ a ∈ slots, q.eval a = s a

/-- An additive engine. Each live party holds its points of two wires and `r` further values. Messages and reader together are
an additive map `lin` of all held values plus an additive map `prod` of the products of two values of one party. The further
values range over a set `others` that does not depend on the wires and holds zero, and they may add `shift` to what is read. -/
structure Engine (M : Type) [AddCommGroup M] (live slots : Finset R) (r : ℕ) where
  lin : (Fin (r + 2) → live → R) →+ (slots → M)
  prod : (Fin (r + 2) → Fin (r + 2) → live → R) →+ (slots → M)
  others : Set (Fin r → live → R)
  shift : (Fin r → live → R) → slots → M
  zero_mem : 0 ∈ others
  shift_zero : shift 0 = 0

/-- The engine reads `out` of the product at each slot, for all wires of degree at most `d` and all further values. -/
def Engine.Reads {live slots : Finset R} {r : ℕ} (E : Engine M live slots r) (V : AddSubgroup R) (out : R →+ M) (d : ℕ) : Prop :=
  ∀ p q : R[X], Wire V slots d p → Wire V slots d q → ∀ x ∈ E.others,
    let held : Fin (r + 2) → live → R := Fin.cons (valuesAt live p) (Fin.cons (valuesAt live q) x)
    E.lin held + E.prod (fun j l => held j * held l) = (fun a : slots => out (p.eval (a : R) * q.eval (a : R))) + E.shift x

/-- An engine serves `live` and `slots` against `f` corrupt parties: at some degree, any `f` live points fit every choice of
the packed values, and an additive engine reads the products. -/
def Serves (V : AddSubgroup R) (out : R →+ M) (live slots : Finset R) (f : ℕ) : Prop :=
  ∃ (d r : ℕ) (E : Engine M live slots r), (∀ C ⊆ live, #C = f → Private V C slots d) ∧ E.Reads V out d

/-- **Whole values.** Let slots hold any ring elements and let the product itself be read. Beside `s` silent parties of `N`, with
secrecy against `f` live ones, an engine serves `k ≥ 1` slots exactly if `2 k ≤ N - s - 2 f + 1`. At `N = 3 f + 1` and `s = f`
this leaves one slot. -/
def Whole : Prop :=
  ∀ (R : Type) [CommRing R] [Nontrivial R] (live slots : Finset R) (N s f : ℕ), Apart live slots → slots.Nonempty →
    #live + s = N → f ≤ #live →
    (Serves ⊤ (.id R) live slots f ↔ 2 * #slots + 2 * f + s ≤ N + 1) ∧
      (N = 3 * f + 1 → s = f → Serves ⊤ (.id R) live slots f → #slots = 1)

/-- **Lanes.** For any `V` and `out`, `2 k + 2 f - 1` live parties serve `k` slots. If `V` is not zero and an engine serves, then
`out` is zero on the product of any two wires of degree at most `f + k - 1` whose product is zero at each live point. So one such
pair with a product that `out` reads as nonzero leaves no engine. -/
def Lanes : Prop :=
  ∀ (R M : Type) [CommRing R] [Nontrivial R] [AddCommGroup M] (V : AddSubgroup R) (out : R →+ M) (live slots : Finset R)
    (f : ℕ), Apart live slots → slots.Nonempty → f ≤ #live →
    (2 * #slots + 2 * f ≤ #live + 1 → Serves V out live slots f) ∧
    (V ≠ ⊥ → Serves V out live slots f → ∀ u v, Wire V slots (f + #slots - 1) u → Wire V slots (f + #slots - 1) v →
      (∀ x ∈ live, u.eval x * v.eval x = 0) → ∀ a ∈ slots, out (u.eval a * v.eval a) = 0)
end LowerBounds.Copies.Rings
