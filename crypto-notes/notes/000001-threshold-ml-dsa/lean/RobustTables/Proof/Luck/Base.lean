import RobustTables.Proof.Sound.Defs
import Common.Tools.OracleTable
import Common.Tools.Calls

/-! # Bounds on lucky events: one table for all oracles

All oracles of a run are cells of one table. Some cells are fixed as functions, and the others are drawn as they are read. -/
noncomputable section
namespace RobustTables.Luck
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open scoped ENNReal

/-- The host that answers from `g` on `P`, and as a random oracle elsewhere. -/
def mixed {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (P : Z → Prop) (g : (z : Z) → V z) (z : Z) (T : Tab V) : PMF (V z × Tab V) :=
  if P z then .pure (g z, T) else ro ν z T
/-- The functions that agree with `g` on `P` and with the table elsewhere. -/
def laid {Z : Type} {V : Z → Type} (P : Z → Prop) (g : (z : Z) → V z) (T : Tab V) : (z : Z) → V z := fun z => if P z then g z else (T z).getD (g z)
/-- The second table holds the first. -/
def Grown {Z : Type} {V : Z → Type} (T T' : Tab V) : Prop := ∀ z v, T z = some v → T' z = some v
/-- The number of cells of a class that a table holds. -/
def filled {Z : Type} {V : Z → Type} (K : Z → Prop) (T : Tab V) : ℕ∞ := {z | K z ∧ T z ≠ none}.encard

variable {p : Profile} (X : Firm p)
abbrev Cell := ((Bytes ⊕ Table X.R) ⊕ X.After) ⊕ X.Ahead
variable {X} in
abbrev Cell.Val : Cell X → Type := Two (Two (Two (fun _ => Out) Table.Val) After.Val) Ahead.Val
abbrev Tabs := Tab (Cell.Val (X := X))
abbrev Host := (z : Cell X) → Tabs X → PMF (z.Val × Tabs X)
variable {X}
/-- The cell of a public oracle ahead of the message, and after it. -/
abbrev fore (z : X.Early) : Cell X := .inr (.inl z)
abbrev aft (z : X.Late) : Cell X := .inl (.inr (.inl z))
/-- The law of each cell. -/
def cellLaw (H : Bytes → Out) (ν : Shares → PMF Pair) : (z : Cell X) → PMF z.Val
  | .inl (.inl (.inl z)) => .pure (H z) | .inl (.inl (.inr z)) => Table.law z | .inl (.inr z) => After.law z | .inr z => Ahead.law ν z
variable (C C' : Finset p.Party) (Q : ℕ) (key : Key)
theorem played_eq {α : Type} (A : X.Player α) : played C C' Q key A = A.serve (host C C' Q key) ({}, {}, {}) := by
  unfold played; congr 1
/-- The law of a move, with the state and the table. -/
abbrev onMove (h : Host X) : (x : Bytes ⊕ X.Move) → X.State × Tabs X → PMF (Two (fun _ => Out) Firm.Move.Reply x × X.State × Tabs X) :=
  under h (host C C' Q key)
/-- The law of an order, with the record of the network, the state and the table. -/
abbrev onOrder (Z : X.Cheats) (h : Host X) : (x : Bytes ⊕ X.Order) → X.Net Z.σ × X.State × Tabs X →
    PMF (Two (fun _ => Out) Order.Reply x × X.Net Z.σ × X.State × Tabs X) :=
  under (onMove C C' Q key h) (network C Z)
/-- The marks of the two counts of moves. -/
def tries : Bytes ⊕ X.Move → Bool | .inr x => x.Tries | _ => false
def others : Bytes ⊕ X.Move → Bool | .inr x => !x.Tries | _ => false
theorem calls_tries {α : Type} {A : X.Player α} {h h' m : ℕ} (c : A.Calls h h' m) : Law.Calls tries A h' := by
  have := c.2.1; convert this using 1; funext x; cases x <;> rfl
theorem calls_others {α : Type} {A : X.Player α} {h h' m : ℕ} (c : A.Calls h h' m) : Law.Calls others A m := by
  have := c.2.2; convert this using 1; funext x; cases x <;> rfl

end RobustTables.Luck
