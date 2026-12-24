import Graupel.Keygen.Joins.Statement.Own
/-! # What the parties store, after all rounds on real messages

These claims take a part of Theorem 2 (i) of proofs/graupel-keygen.md to the game of Own, the part that a list of stores shows. Two honest
parties store one table, one handle and one key for their pair, on one history. And each T of them hold shares with one value at 0, which
asks nothing unless more than T honest parties store. The bound is that of Own at the value 0, with its terms and limits, and for the
first session that stores. It is coarser than the bound of Theorem 2 in proofs/graupel-keygen.md. In the setting of the figures of Own it is near 2 ^ (-128.9), 2 ^ (-126.4), 2 ^ (-125.9) and
2 ^ (-123.6) for 2, 17, 25 and 128 honest parties (computed), where the terms of that theorem give 2 ^ (-129.4). Each solver decides Apart. As written this is a
search over pairs of sets, 2 ^ 248 pairs at 64 of 128, and interpolation through T stores decides it in about N T products, which no claim
writes out. The claims do not say that
this value is the opening key, that the table is true or that its errors are short, since no list of stores shows the engine's secrets.
The mark, the openers and resharing are left out. -/
noncomputable section
namespace Graupel.Keygen.Joins
open Classical Finset Common
variable {D : Type}

/-- The later game that lists its stores, newest first, and tests the list. -/
def ledger (test : List (Stored D) → Prop) : After D Unit :=
  { S := List (Stored D), Q := Empty, R := Empty.elim, isOracle := nofun, init := [], answer := nofun, store := List.cons
    last _ l := pure (test l) }
/-- Two stores differ in the table, the handle, the origin, the record or the key of their pair. -/
def Differ (l : List (Stored D)) : Prop := ∃ y ∈ l, ∃ z ∈ l, let p := y.secrets; let q := z.secrets
  p.table ≠ q.table ∨ p.handle ≠ q.handle ∨ y.origin ≠ z.origin ∨ y.formed ≠ z.formed ∨ p.keys q.id ≠ q.keys p.id
/-- Two sets of T parties that stored the shares x give different values at 0. -/
def Apart (T : ℕ) (l : List (Stored D)) : Prop := ∃ (x : Party → RQ) (U V : Finset Party), #U = T ∧ #V = T ∧
  (∀ j ∈ U ∪ V, ∃ y ∈ l, y.secrets.id = j ∧ y.secrets.share = x j) ∧ ∑ j ∈ U, lagrange U j • x j ≠ ∑ j ∈ V, lagrange V j • x j

/-- **Stores agree.** -/
def Stores.Agree : Prop := ∀ T N C R (J : Links.Joint (Program.setup T N C R)) loads,
  Links.Joins.Own.Within J loads (F := ledger Differ) fun _ _ _ => 0
/-- **Stored shares lie on one sharing.** -/
def Stores.Fit : Prop := ∀ T N C R (J : Links.Joint (Program.setup T N C R)) loads,
  Links.Joins.Own.Within J loads (F := ledger (Apart T)) fun _ _ _ => 0
end Graupel.Keygen.Joins
