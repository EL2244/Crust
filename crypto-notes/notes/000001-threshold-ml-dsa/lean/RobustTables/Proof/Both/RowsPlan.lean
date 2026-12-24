import RobustTables.Statement.Both.Game
import RobustTables.Proof.Sworn.Defs

/-! # The account of a run: steps on its shape -/
noncomputable section
namespace RobustTables.Rowing
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint
variable {p : Profile} {X : Firm p} (J : X.Joint) [Fintype X.R.Slot] [Fintype X.R.R₁]

/-- A bound on the elements that a party sends in a run. -/
def elements : ℕ := (J.R.deep + 2) * Fintype.card J.R.Pos
/-- A bound on the products in the account of a run. -/
def products (b : Name) : ℕ := let s := Fintype.card X.R.Slot
  elements J * ((X.attempts b).length * 2816 + s * 8 ^ J.R.deep) + s * (s + 2817)
/-- The caps on rows, inputs and levels have room for the account of each run. -/
structure Roomy : Prop where
  rows : elements J + Fintype.card X.R.Slot + 1 ≤ J.Y.cap
  wide : Fintype.card X.R.Slot ≤ J.Y.wide
  blocks : ∀ b, ∀ n ≤ products J b, 0 < n → (∀ k ∈ J.Y.blocks n, 1 ≤ k ∧ k ≤ 8) ∧ n < (J.Y.blocks n).prod ∧ (J.Y.blocks n).length ≤ J.Y.deep

/-- The account of a run is admitted, if it holds no more messages than a run has rounds. -/
def RoomyAdmitted : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Joint) [Fintype X.R.Slot] [Fintype X.R.R₁] (C : Finset p.Party) (b : Name) (j : p.Party)
  (r : J.Record), J.Ok C → Roomy J → r.said.length ≤ J.R.deep + 2 → Admitted C (onRun b j r)
/-- The four statements on values of the game below are admitted on the larger hand. -/
def WiderAdmitted : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Joint) [Fintype X.R.Slot] [Fintype X.R.R₁] (C C' : Finset p.Party) (ε : ℝ) (a : Pairs.All X)
  (F : X.Front) (j : p.Party) (c : X.Fore ⊕ X.Aft), X.Fine C C' ε → J.Ok C → Admitted C (wider (J := J) (Sworn.statementOf J.Y a F j c))

end RobustTables.Rowing
