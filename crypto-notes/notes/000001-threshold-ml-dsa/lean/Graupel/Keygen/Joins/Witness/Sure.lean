import Graupel.Keygen.Joins.Statement.Later
import Graupel.Witness.RunSpec
/-! # A program that wins a later game once parties have stored one table -/
noncomputable section
namespace Graupel.Keygen.Joins.Control
open Classical Function Common
variable {D α : Type} (F : After D α)

/-- A program that makes moves of the later game and calls oracles. -/
abbrev Closer := Prog (F.Q ⊕ Oracle) (Two F.R Oracle.Ans) α
/-- The program against the later game from the state s, and the verdict. -/
def closing (p : Closer F) (s : F.S) : Prog Oracle Oracle.Ans Prop := do
  let r ← p.serve (fun | .inl x, s => F.answer x s | .inr z, s => (·, s) <$> call z) s
  F.last r.1 r.2
/-- Let one or more parties store a table t whose key has a short solution, with no move before. Then p t wins on all answers of the
oracles and all draws. -/
def Sure (p : Table → Closer F) : Prop := ∀ t : Table, (∃ s, Graupel.Control.Opens t.pk s) → ∀ l : List (Stored D), l ≠ [] →
  (∀ y ∈ l, y.secrets.table = t) → ∀ g, ∀ b ∈ (fixed g (closing F (p t) (l.foldr F.store F.init))).support, b
/-- The same, once each party below N has stored. -/
def SureAll (N : ℕ) (p : Table → Closer F) : Prop := ∀ t : Table, (∃ s, Graupel.Control.Opens t.pk s) → ∀ l : List (Stored D), l ≠ [] →
  (∀ i : Party, i.val < N → ∃ y ∈ l, y.secrets.id = i) → (∀ y ∈ l, y.secrets.table = t) →
  ∀ g, ∀ b ∈ (fixed g (closing F (p t) (l.foldr F.store F.init))).support, b
end Graupel.Keygen.Joins.Control
