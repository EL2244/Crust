import Gyre.Reshare.QuantumStock
import Gyre.Reshare.Proof.LuckQuantum
import Gyre.Reshare.Proof.StrongQuantum
import Gyre.Engine.Proof.QuantumStock
/-! # The bound with named circuits -/
noncomputable section
namespace Gyre.Reshare
open Common Classical Quantum
open scoped BigOperators

theorem quantumToStock_of (h₁ : AgainstQuantum) : QuantumToStock := fun p H E A NG N a q d h M L caps ha sends hL => by
  have e (g) : (onlineLayer H E g N).run A.shadow = toOnline H E g N (A.shadow ()) := funext ((staysQuantum p H E g N).1 (A.shadow ()))
  refine Engine.byCircuits H E L (fun g => (staysQuantum p H E g N).2) caps sends (fun g => ?_) ?_
  · rw [e]; exact starts H E g N _
  · simp only [e]; exact (h₁ p H E A NG N a q d h caps ha).2 L hL
theorem Strong.quantumToStock_of (h₁ : Strong.AgainstQuantum) : Strong.QuantumToStock := fun p H E A NG N a q d h M L caps ha sends hL => by
  have e (g) : (Strong.releasedLayer H E g N).run A.shadow = Strong.toReleased H E g N (A.shadow ()) :=
    funext ((Strong.staysQuantum p H E g N).1 (A.shadow ()))
  refine Engine.byStrongCircuits H E L (fun g => (Strong.staysQuantum p H E g N).2) caps sends (fun g => ?_) ?_
  · rw [e]; exact Strong.starts H E g N _
  · simp only [e]; exact (h₁ p H E A NG N a q d h caps ha).2 L hL
end Gyre.Reshare
