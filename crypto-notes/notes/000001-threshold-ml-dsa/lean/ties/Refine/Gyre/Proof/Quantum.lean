import Gyre.Party.Quantum.Main
import Gyre.Prf.Bytes.Main
import Refine.Gyre.Proof.Members
import Refine.Gyre.Statement.Quantum
/-! # The quantum bound passes to the code, since the two games are won equally often -/
namespace Refine.Gyre
theorem againstQuantum : AgainstQuantum := fun w wide p κ X A NG N L a F G q d h n k x pre caps sends => by
  rw [played w p κ X wide NG N A.shadow n k x]
  exact _root_.Gyre.Party.Lifted.Main.againstQuantum wide p κ _ _ _ A NG N L a F G q d h pre caps sends
theorem withPrfs : WithPrfs := fun w wide p κ X A K _ _ f F F' NG N L a b G q d h k x pre caps sends => by
  rw [played w p κ X wide NG N A.shadow pre.1.1 k x]
  exact _root_.Gyre.Prf.Bytes.Main.unforgeable wide p κ _ _ _ A K f F F' NG N L a b G q d h pre caps sends
theorem tables : Tables := by
  intro p κ g M ids links x s hx
  cases x <;> simp at hx
  exact ⟨.ret (g _), trivial, rfl⟩
end Refine.Gyre
