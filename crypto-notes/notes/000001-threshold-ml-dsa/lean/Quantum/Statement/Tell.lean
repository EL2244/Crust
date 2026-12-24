import Quantum.Statement.Squared
import Common.Prog
/-! # The rules Opens and Tells, for quantum adversaries

The adversary makes flagged calls. Its routines are asks on one stem each, in q slots and d layers, and it makes h
classical asks. Quantum.Statement.Squared states Squared.

In Opens a classical ask costs as much as a layer of one slot. So h asks are charged 16 h²/|K| in Opens, and 4 h² μ in
Resists and Squared under Tells. The bound says nothing once h reaches sqrt|K|/4. Both
rules take routines on one stem, and routines on several stems are not covered. -/
noncomputable section
namespace Quantum
open Classical Common Common.Tell
/-- Keys that open later cost an additive term 16 (sqrt(d q) + h)² / |K|. -/
def OpensRule : Prop := ∀ (Q α : Type) (R : Q → Type) (A : Attacker Unit (Bool × Q) (fun c => R c.2) α) o (stem : Q → Q)
  (q d h : ℕ), A.Meets (asks o) (Stems (asks o) (Prod.map id stem) · [] 1) q d h →
  Opens o stem (A.shadow ()) (2 * (√(d * q) + h)) 0
/-- The three rules on flagged calls, at one pair of values. -/
def TellsRule : Prop := ∀ (Q α : Type) (R : Q → Type) (A : Attacker Unit (Bool × Q) (fun c => R c.2) α) o (stem : Q → Q)
  (q d h : ℕ), A.Meets (asks o) (Stems (asks o) (Prod.map id stem) · [] 1) q d h →
  Tells o (A.shadow ()) (2 * (√(d * q) + h)) 0 stem
/-- A control: Opens fails at the pair c = 2 sqrt(d q) and m = h. It does not say which larger values are the least. -/
def OpensFailsAtPair : Prop := ∃ (Q α : Type) (R : Q → Type) (A : Attacker Unit (Bool × Q) (fun c => R c.2) α) (o : Q → Bool)
  (q d h : ℕ), A.Meets (asks o) (Stems (asks o) id · [] 1) q d h ∧ ¬ Opens o id (A.shadow ()) (2 * √(d * q)) h
/-- A witness: one slot in one layer opens a gap above the value 1/|K| of one classical ask. -/
def OpensGains : Prop := ∃ (Q α : Type) (R : Q → Type) (A : Attacker Unit (Bool × Q) (fun c => R c.2) α) (o : Q → Bool),
  A.Meets (asks o) (Stems (asks o) id · [] 1) 1 1 0 ∧ ¬ Opens o id (A.shadow ()) 0 1
end Quantum
