import Aggregate.Outer.Statement.Chains

/-!
# Calls keyed by an identifier

An identifier here is any key: the built check takes the hash of a list's identifier and the statement. The calls that
give identifiers are shared. Each other call carries an identifier beside its input, so the hash splits
into one copy for each identifier. The counts that bound extraction carry over with the same constants.
-/

noncomputable section
namespace Aggregate.Outer
open Classical Aggregate.Iop.Chains
open Compressed (DB)
variable {C V : Type} (I : Type) (S : SysFR C V) (shared : S.Label → Prop)

/-- An input with no identifier, or with one. -/
abbrev Keyed (C : Type) := Option I × C
variable {I S}
/-- The identifier that a call with the label `p` carries in the copy `k`. -/
def tag (k : I) (p : S.Label) : Option I := if shared p then none else some k
/-- The call that stands for `c` in the copy `k`. -/
def place (k : I) (c : C) : Keyed I C := (tag shared k (S.label c), c)
/-- The database as the copy `k` reads it. -/
def view (k : I) (D : DB (Keyed I C) V) : DB C V := fun c => D (place shared k c)
variable (I S) in
/-- All copies as one family of chains. -/
def keyed : SysFR (Keyed I C) V where
  Label := Option I × S.Label
  Key := S.Key
  Ch := I × S.Ch
  label c := (c.1, S.label c.2)
  key c := S.key c.2
  lkind p := S.lkind p.2
  field c p := c.1.bind fun k => if p.1 = tag shared k p.2 then S.field c.2 p.2 else none
  last ch := place shared ch.1 (S.last ch.2)
  rd D ch := place shared ch.1 '' S.rd (view shared ch.1 D) ch.2
  bad D ch := S.bad (view shared ch.1 D) ch.2

/-- **Keyed calls.** Let shared calls be no rounds and hold no pointer. Then the union of the copies meets the same
counts, and a failure in one copy is a failure of the union. -/
def KeyedCalls : Prop :=
  ∀ (C V I : Type) [Fintype V] (S : SysFR C V) (shared : S.Label → Prop) (N : NumsFR), N.Ok →
    (∀ p, shared p → S.lkind p ≠ .cv) → (∀ c p, shared (S.label c) → S.field c p = none) → MeetsFR S N →
    MeetsFR (keyed I S shared) N ∧ ∀ k D, S.sys.PP (view shared k D) → (keyed I S shared).sys.PP D

end Aggregate.Outer
