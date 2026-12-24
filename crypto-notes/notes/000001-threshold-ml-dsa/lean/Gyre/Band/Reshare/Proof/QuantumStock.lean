import Gyre.Band.Reshare.QuantumStock
import Gyre.Band.Reshare.Proof.Quantum
import Gyre.Band.Engine.Proof.QuantumStock
/-! # The bound with named circuits -/
noncomputable section
namespace Gyre.Band.Reshare
open Common Classical Quantum
open scoped BigOperators

theorem quantumToStock_of (h₁ : AgainstQuantum) : QuantumToStock := fun p H E A NG N a q d h M L caps ha sends hL => by
  have e (g) : (bandLayer H E g N).run A.shadow = toBand H E g N (A.shadow ()) := funext ((staysQuantum p H E g N).1 (A.shadow ()))
  refine Gyre.Engine.byForgers H E L (toStock _ L) (Engine.run_stock H E L) (fun _ => inferInstanceAs (IsEmpty Empty))
    (fun g => (staysQuantum p H E g N).2) caps sends (fun g => asksOnce' _ L N _ ?_) ?_
  · rw [e]; exact starts H E g N _
  · simp only [e, ← add_assoc]; exact h₁ p H E A NG N a q d h L caps ha hL
end Gyre.Band.Reshare
