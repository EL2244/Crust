import Quantum.Statement.Model
import Common.OracleGames.Statement.Tell
import Common.Prog
/-! # The rule Squared, for quantum adversaries

The adversary makes flagged calls. Its routines are asks, each on at most j stems, in q slots and d layers, and it makes h
classical asks. -/
noncomputable section
namespace Quantum
open Classical Common
/-- Hiding values that never show costs an additive term of the order j d q μ. -/
def SquaredRule : Prop := ∀ (Q α : Type) (R : Q → Type) (A : Attacker Unit (Bool × Q) (fun c => R c.2) α) o (stem : Q → Q)
  (j q d h : ℕ), A.Meets (Tell.asks o) (Stems (Tell.asks o) (Prod.map id stem) · [] j) q d h →
  Tell.Squared o stem (A.shadow ()) (2 * √(j * d * q)) h
end Quantum
