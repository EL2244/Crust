import Cost.Statement.StockQuantum
import Quantum.Witness.ModelClaims
import Quantum.Lift.Statement.Floors
/-! # Controls: the quantum forms of a counted reduction need the adversary's queries

`Unrolls` does not name its program, so its content lies in its counts. These controls show that the counts bind. -/
noncomputable section
namespace Cost.Budgets
open Classical Common Quantum Superposed
open Data (code)

abbrev One (_ : Unit) := ZMod 2
/-- One query in superposition, whose answer is measured. -/
def peek : Attacker Unit Unit One Bool := More.reads (.ask () .ret)
/-- The reduction that passes the query on and hands in the output. -/
def passing : Reduction := ⟨.pair .id (.num 0), .comp .ask .fst, .id, .fst⟩
/-- **No program of the usual model stands for it** with no classical call and no query, or with no classical call and no layer. -/
def NeedsQuery : Prop := peek.Caps (fun _ => true) 1 1 1 0 ∧ ∀ (E : Library) q d, q = 0 ∨ d = 0 →
  ¬ Unrolls Bool One E 2 Sum.isLeft passing (fun _ => true) peek () q d 0
/-- **The quantum program keeps three slots and two layers** of an adversary that has them, under each reduction of the ladder. -/
def KeepsSlots : Prop := ∀ (O : Ladder.Oracles) (α' : Type) [Data α'] [Nonempty α'] (M : Reduction) f a q d (i : Ladder.Instance),
  let A : O.Forger := Floors.twice f a
  (∀ j k, Lifted α' O.R O.library M Sum.isLeft A i (fun _ => true) k j q d → 3 ≤ q ∧ 2 ≤ d) ∧
  ∀ n T h, O.Carries Ladder.Instance α' M A n T q d h → 3 ≤ q ∧ 2 ≤ d
end Cost.Budgets
