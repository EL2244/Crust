import Gyre.Band.Engine.QuantumStock
import Gyre.Band.Engine.Proof.Quantum
import Gyre.Band.Engine.Proof.Good
import Gyre.Band.Main
import Gyre.Engine.Proof.QuantumStock
/-! # The bound with named circuits -/
noncomputable section
namespace Gyre.Band.Engine
open Common Classical Gyre.Engine Quantum
open scoped BigOperators

theorem run_stock (H E L first B k) : (stockLayer H E L first).run B k = first k >>= toStock (.plain H E) L B := by
  refine (run_codeLayer ..).trans (congrArg _ (funext fun pk => ?_))
  rw [serve_still, bind_map_left]
  refine (bind_pure (m := Prog _ (Signer H E)) _).trans ?_
  unfold toStock
  exact congrArg (Prog.via · (B pk)) (funext fun x => by rcases x with y | ⟨d, m⟩ <;> rfl)
theorem quantumToStock_of (h₁ : AgainstQuantum) : QuantumToStock := fun p H E A NG N a q d h M L ok caps ha sends hL => by
  have e (g) : (bandLayer H E g N).run A.shadow = toBand H E g N (A.shadow ()) := funext ((staysQuantum p H E g N).1 (A.shadow ()))
  refine byForgers H E L (toStock _ L) (run_stock H E L) (fun _ => inferInstanceAs (IsEmpty Empty))
    (fun g => (staysQuantum p H E g N).2.1) caps sends (fun g => asksOnce' _ L N _ ?_) ?_
  · rw [e]; exact starts H E g N _
  · simp only [e, ← add_assoc]; exact h₁ p H E A NG N a q d h L ok caps ha hL
end Gyre.Band.Engine
