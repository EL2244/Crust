import Common.Dist

/-! # The engine on seeds: points, values and their kinds

Holders keep *points* of shared values. A value is drawn from *pieces*, one for each set `U` of `f` holders, and the holders
outside `U` can read the piece of `U`. This file defines points over any commutative ring in which the points of holders have
unit differences, so it covers fields and Galois rings. A value stands at a *slot*, which is 0 in the plain engine.

This file follows `proofs/seed-engine.md` and, for slots, `proofs/seed-engine-packed.md`. *Preparers* are the holders that send
in a batch. A *kind* has the form of a row of the table of rings (`Witness.Rings` builds each row): what is sent, where points lie, and the map `pr` from points to what is sent.

The claims that `Lemmas.Main` proves are separate lemmas. They state no protocol, functionality or simulator of the engine. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical
open scoped Polynomial

/-- The sets of `f` holders. Each has a seed, which the other holders keep. -/
abbrev Sets (H : Type) (f : ℕ) := {U : Finset H // #U = f}

/-- A point for each holder, with unit differences. -/
structure Points (H R : Type) [CommRing R] where
  x : H → R
  apart : ∀ j l, j ≠ l → IsUnit (x j - x l)

namespace Points
variable {H R : Type} [CommRing R] (π : Points H R) {f : ℕ}

/-- A slot differs from the point of each holder by a unit. -/
def Slot (a : R) : Prop := ∀ j, IsUnit (a - π.x j)

/-- `φ_U(z)`, for the polynomial with zeros on `U` and the value 1 at the slot `a`. -/
def phi (a : R) (U : Finset H) (z : R) : R := ∏ u ∈ U, (z - π.x u) * Ring.inverse (a - π.x u)

/-- The point of holder `j` of the value with pieces `p`. It reads the sets without `j` only. -/
def point [Fintype H] (a : R) (p : Sets H f → R) (j : H) : R := ∑ U : Sets H f with j ∉ U.1, p U * π.phi a U.1 (π.x j)

/-- The Lagrange weight `L_j` at `a` over the panel `P`. -/
def weight (a : R) (P : Finset H) (j : H) : R := ∏ l ∈ P.erase j, (a - π.x l) * Ring.inverse (π.x j - π.x l)

/-- The points `y` of the holders in `S` lie on a polynomial of degree at most `d` with the value `v` at `a`. -/
def Shares (a : R) (S : Set H) (d : ℕ) (y : H → R) (v : R) : Prop :=
  ∃ g : R[X], g.natDegree ≤ d ∧ g.eval a = v ∧ ∀ j ∈ S, g.eval (π.x j) = y j

/-- The point of `j` on the polynomial of degree at most `#B` with the value `v` at `a` and the points `y` on `B`. -/
def fill (a : R) (B : Finset H) (v : R) (y : H → R) (j : H) : R :=
  v * π.phi a B (π.x j) + ∑ l ∈ B, y l * ((π.x j - a) * Ring.inverse (π.x l - a) * π.phi (π.x l) (B.erase l) (π.x j))

end Points

/-- The pieces of a value that is known to `i`: zero at the sets that hold `i`. -/
def without {H R : Type} [Zero R] {f : ℕ} (i : H) (p : Sets H f → R) : Sets H f → R := fun U => if i ∈ U.1 then 0 else p U

/-- A kind of values, for holders `H` and slots `σ`. Messages, masks and replies lie in `V`, points lie in `P`, and the values of
wires lie in the subring `W`. For bits `V = W = GF(2)`. For values modulo `2ⁿ`, `W` is the integers modulo a fixed `2ᵐ` with `n ≤ m` in a Galois ring (`m = 4` in the table of rings),
`up` reads a value as an integer below `2ⁿ`, and `pr` takes coordinate 0 modulo `2ⁿ`. For the residues of the table and for whole values
`V = W = P`. The claims on `W` stand in `Statement.Rows`. -/
structure Kind (H σ : Type) where
  V : Type
  P : Type
  [group : AddCommGroup V] [fin : Fintype V] [ring : CommRing P]
  pts : Points H P
  slot : σ → P
  isSlot : ∀ s, pts.Slot (slot s)
  W : Subring P
  pr : P →+ V
  up : V → P
  up_mem : ∀ v, up v ∈ W
  pr_up : ∀ v, pr (up v) = v

attribute [instance] Kind.group Kind.fin Kind.ring

/-- A public map from wires of one kind to wires of another. It is additive, it commutes with points and slots, and it keeps
values. A public coefficient in `W`, an embedding of rings, reduction modulo 2 and a bit times 8 are such maps. -/
structure Kind.Map {H σ : Type} (k k' : Kind H σ) where
  map : k.P →+ k'.P
  point : ∀ j y, map (k.pts.x j * y) = k'.pts.x j * map y
  slot : ∀ s y, map (k.slot s * y) = k'.slot s * map y
  value : ∀ y ∈ k.W, map y ∈ k'.W

/-- The number `k` of elements of the residue field of a local ring. -/
def residues (Λ : Type) [CommRing Λ] [IsLocalRing Λ] : ℕ := Nat.card (IsLocalRing.ResidueField Λ)

/-- `±x`, with `+` if `j < l`. -/
def signed {H A : Type} [LinearOrder H] [AddCommGroup A] (j l : H) (x : A) : A := if j < l then x else -x

end SeedEngine
