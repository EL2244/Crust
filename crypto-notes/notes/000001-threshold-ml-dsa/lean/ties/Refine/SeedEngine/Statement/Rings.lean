import SeedEngine.Statement.Tree
import SeedEngine.Statement.Slots
import Mathlib.RingTheory.AdjoinRoot
/-! # The rings, points and weights of the engine on seeds

Section 1 of specs/seed-engine.md, with no code in sight. The field E of the points of bits is read as its image in K, so an
element of E is an element of K. A set of holders is a number with one bit for each member. -/
noncomputable section
namespace Refine.SeedEngine
open Finset Polynomial Classical _root_.SeedEngine

/-- The sum of z^i over the bits i that are set in n. -/
def digits {R : Type} [CommRing R] (z : R) (n : ℕ) : R := ∑ i ∈ range n.size with n.testBit i, z ^ i

abbrev q : ℕ := 8380417
abbrev Fq := ZMod q
/-- K = GF(2)[x] / (x^256 + x^10 + x^5 + x^2 + 1). -/
abbrev K := AdjoinRoot (X ^ 256 + X ^ 10 + X ^ 5 + X ^ 2 + 1 : (ZMod 2)[X])
/-- F = F_q[X] / (X^11 - 2). -/
abbrev F := AdjoinRoot (X ^ 11 - C 2 : Fq[X])
/-- The element x of K. -/
def gen : K := AdjoinRoot.root _
/-- The element X of F. -/
def genF : F := AdjoinRoot.root _
/-- A residue as an element of F. -/
def inF (a : Fq) : F := AdjoinRoot.of _ a

/-- The degree m of E for n points. -/
def degree (n : ℕ) : ℕ := if n < 4 then 2 else if n < 16 then 4 else 8
def Degree (m : ℕ) : Prop := m = 2 ∨ m = 4 ∨ m = 8
/-- The low terms of the modulus of E, one bit for each. -/
def lowTerms (m : ℕ) : ℕ := if m = 8 then 0x1b else 3
/-- The image of z in K. -/
def zeta (m : ℕ) : K := gen ^ ((if m = 8 then 5 else 1) * ((2 ^ 256 - 1) / (2 ^ m - 1)))
/-- The element of E with the binary digits of a. -/
def inE (m a : ℕ) : K := digits (zeta m) a
/-- The coordinates of an element of E, as a number below 2^m. -/
def coords (m : ℕ) (y : K) : ℕ := epsilon fun a => a < 2 ^ m ∧ inE m a = y
/-- pr takes the coefficient of z^0. -/
def pr (m : ℕ) (y : K) : Bool := (coords m y).testBit 0

/-- The members of a set. -/
def members (U : ℕ) : Finset ℕ := (range 32).filter fun j => U.testBit j
/-- The points of holder j in E and modulo q. -/
def pointE (m j : ℕ) : K := inE m (j + 1)
def pointQ (j : ℕ) : Fq := (j + 1 : ℕ)
/-- The value at holder j of the polynomial with zeros on U and the value 1 at a, for the points x. -/
def phi {R : Type} [CommRing R] (x : ℕ → R) (a : R) (U j : ℕ) : R := ∏ u ∈ members U, (x j - x u) * Ring.inverse (a - x u)
/-- The Lagrange weight of holder j at a over the panel P. -/
def weight {R : Type} [CommRing R] (x : ℕ → R) (a : R) (P j : ℕ) : R :=
  ∏ l ∈ (members P).erase j, (a - x l) * Ring.inverse (x j - x l)
/-- The nodes of the check. -/
def nodeK (i : ℕ) : K := digits gen i
def nodeF (i : ℕ) : F := i

/-- **The rings are those of the table.** K and F are fields with 2^256 and q^11 elements, and x generates the units of K. The image
of z is a root of the modulus of E, and the 2^m elements of E are distinct and closed under products and inverses. The nodes are
distinct. -/
def Fields : Prop :=
  IsField K ∧ Nat.card K = 2 ^ 256 ∧ orderOf gen = 2 ^ 256 - 1 ∧ IsField F ∧ Nat.card F = q ^ 11 ∧ Nodes nodeK ∧ Nodes nodeF ∧
  ∀ m, Degree m → zeta m ^ m = inE m (lowTerms m) ∧ ∀ a < 2 ^ m, coords m (inE m a) = a ∧
    (∀ b < 2 ^ m, ∃ c < 2 ^ m, inE m a * inE m b = inE m c) ∧ ∃ c < 2 ^ m, Ring.inverse (inE m a) = inE m c

/-- The set U among n holders. -/
def among (n U : ℕ) : Finset (Fin n) := univ.filter fun j => U.testBit j

/-- **These are the functions of the model.** The points of n holders have unit differences, in E for n < 2^m and modulo q, and
phi and weight are those of SeedEngine.Points. -/
def Joined : Prop := ∀ n ≤ 32,
  (∀ m, Degree m → n < 2 ^ m → ∃ π : Points (Fin n) K, ∀ j, π.x j = pointE m j) ∧
  (∃ π : Points (Fin n) Fq, ∀ j, π.x j = pointQ j) ∧
  ∀ (R : Type) [CommRing R] (π : Points (Fin n) R) (x : ℕ → R), (∀ j, π.x j = x j) → ∀ a, ∀ U < 2 ^ n, ∀ j : Fin n,
    phi x a U j = π.phi a (among n U) (π.x j) ∧ weight x a U j = π.weight a (among n U) j

end Refine.SeedEngine
