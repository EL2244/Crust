import Gyre.Prf.ReadsOn.Statement
import Gyre.Engine.ReadsOn.Proof
noncomputable section
namespace Gyre.Prf.ReadsOn

theorem quantum_of (u : Short) : Quantum := fun p X E A F NG N a q d h M L a₁ a₂ a₃ a₄ a₅ =>
  have y := (u p X.out E A F NG N a q d h M L a₁ a₂ a₃ a₄ a₅).1
  have s := sub_le_iff_le_add.2 ((Engine.ReadsOn.step p E NG N (A.shadow ())).2 X)
  ⟨fun pre S n => ⟨s.trans (y.1 pre S n).1, s.trans (y.1 pre S n).2.1, (y.1 pre S n).2.2⟩, y.2⟩
end Gyre.Prf.ReadsOn
