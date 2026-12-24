import Ml87.Quantum.Statement.Squared
import Common.Prog
-- A copy of `Quantum.Statement.Tell` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The rules Opens and Tells, for quantum adversaries -/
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
/-- A witness: one slot in one layer opens a gap above the value 1/|K| of one classical ask. -/
def OpensGains : Prop := ∃ (Q α : Type) (R : Q → Type) (A : Attacker Unit (Bool × Q) (fun c => R c.2) α) (o : Q → Bool),
  A.Meets (asks o) (Stems (asks o) id · [] 1) 1 1 0 ∧ ¬ Opens o id (A.shadow ()) 0 1
end Quantum
