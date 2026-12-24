import Aggregate.Statement.QuantumTables
/-! # Keyed functions for each finite set of values

The reductions of `Statement.QuantumTables` take keyed functions whose values are uniform and independent on each set of `N`
points. `Quantum.Polys` gives them for values in one field with at least as many elements as points. Here the values lie in
any finite set. The key holds one polynomial of degree below `N` over each of a few fields, and a fixed map turns the
values of the polynomials into one value. A set of `∏ p ^ a` values takes one field for each prime `p`, and `a` coordinates
of its elements. Two families of points take two keys.

Limits. A read costs `N` products in each field, which Lean does not count. `primeFields` numbers points and values in an
order that it does not name. `Statement.QuantumFields` writes out fields, codes and maps for the types of the built schemes. -/
noncomputable section
namespace Aggregate.Quantum.Tables
open Classical Common Function _root_.Quantum
variable {Z Z' V : Type} {E : Z → Type} {E' : Z' → Type}

/-- Finite fields, a code of each point in each field, and a map from one element of each field to a value. -/
structure Fields (Z V : Type) where
  (ι : Type) (F : ι → Type) [finite : Fintype ι] [field : ∀ i, Field (F i)] [size : ∀ i, Fintype (F i)]
  code : ∀ i, Z → F i
  out : (∀ i, F i) → V
attribute [instance] Fields.finite Fields.field Fields.size
/-- Distinct points have distinct codes, and uniform elements give a uniform value. -/
def Fields.Fits [Fintype V] [Nonempty V] (X : Fields Z V) : Prop :=
  (∀ i, Injective (X.code i)) ∧ (unif (∀ i, X.F i)).map X.out = unif V
/-- The key is `N` coefficients in each field. The value at a point reads each polynomial at the point's code. -/
def Fields.keyed (X : Fields Z V) (N : ℕ) : Keyed fun _ : Z => V :=
  ⟨∀ i, Fin N → X.F i, unif _, fun k z => X.out fun i => ∑ j, k i j * X.code i z ^ (j : ℕ)⟩

/-- The element of `V` that has the number of `z`, modulo the size of `V`. -/
def numbered (V : Type) [Fintype Z] [Fintype V] [Nonempty V] (z : Z) : V :=
  (Fintype.equivFin V).symm (Fin.ofNat _ (Fintype.equivFin Z z))
/-- The first `a` coordinates of an element of the field with `p ^ d` elements. -/
def coords (p d a : ℕ) [Fact p.Prime] (x : GaloisField p d) (i : Fin a) : ZMod p :=
  if h : i.1 < Module.finrank (ZMod p) (GaloisField p d) then (Module.finBasis (ZMod p) (GaloisField p d)).repr x ⟨i, h⟩ else 0
instance {n : ℕ} (p : n.primeFactors) : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
/-- For each prime power `p ^ a` in the number of values, the least field of characteristic `p` with at least `p ^ a` elements
and at least as many elements as points. -/
def primeFields (Z V : Type) [Fintype Z] [Fintype V] [Nonempty V] : Fields Z V where
  ι := (Fintype.card V).primeFactors
  F p := GaloisField p (max ((Fintype.card V).factorization p) (Nat.clog p (Fintype.card Z)))
  size _ := Fintype.ofFinite _
  code p := @numbered Z _ _ (Fintype.ofFinite _) _
  out x := numbered V fun p : (Fintype.card V).primeFactors => coords p _ ((Fintype.card V).factorization p) (x p)

/-- Two keyed functions with independent keys, as one. -/
def Keyed.pair (k : Keyed E) (k' : Keyed E') : Keyed (Two E E') :=
  ⟨k.Key × k'.Key, k.ω.bind fun a => k'.ω.map (a, ·), fun κ => fun | .inl z => k.tab κ.1 z | .inr z => k'.tab κ.2 z⟩
/-- One family of points of a keyed function. -/
def Keyed.left (k : Keyed (Two E E')) : Keyed E := ⟨k.Key, k.ω, fun κ z => k.tab κ (.inl z)⟩
@[inherit_doc Keyed.left] def Keyed.right (k : Keyed (Two E E')) : Keyed E' := ⟨k.Key, k.ω, fun κ z => k.tab κ (.inr z)⟩

/-- **Keyed functions exist** for finitely many points and each finite set of values, with the stated number of keys. -/
def Keys : Prop :=
  (∀ (Z V : Type) [Fintype V] [Nonempty V] (X : Fields Z V) (N : ℕ), X.Fits →
    (X.keyed N).Wise N ∧ Nat.card (X.keyed N).Key = (∏ i, Fintype.card (X.F i)) ^ N) ∧
  (∀ (Z V : Type) [Fintype Z] [Fintype V] [Nonempty V] (N : ℕ), let k := (primeFields Z V).keyed N
    (primeFields Z V).Fits ∧ k.Wise N ∧
      Nat.card k.Key ≤ (max 1 (Fintype.card Z) ^ (Fintype.card V).primeFactors.card * Fintype.card V) ^ N) ∧
  ∀ (Z Z' : Type) (E : Z → Type) (E' : Z' → Type) [∀ z, Fintype (E z)] [∀ z, Nonempty (E z)] [∀ z, Fintype (E' z)]
    [∀ z, Nonempty (E' z)] (N : ℕ),
    (∀ (k : Keyed E) (k' : Keyed E'), k.Wise N → k'.Wise N → (k.pair k').Wise N) ∧
    ∀ k : Keyed (Two E E'), k.Wise N → k.left.Wise N ∧ k.right.Wise N
end Aggregate.Quantum.Tables
