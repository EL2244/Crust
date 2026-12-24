import Quantum.Witness.ReprogramClaims
import Quantum.Proof.BaseServe
import Common.OracleGames.Witness.Rule
import Common.Prog
import Common.Oracle
/-! # The control on classical calls -/
noncomputable section
namespace Quantum.ReprogramWit
open Classical Common
/-- Registers with one basis state. -/
def point : Regs := { X := Unit, V := Unit, W := Unit, K := 0 }
theorem needsClassical : NeedsClassical := by
  refine ⟨⟨point, fun _ => 1, fun _ => after Reprogram.probe .ret⟩, ⟨?_, fun _ => ?_⟩, ?_⟩
  · have : Fintype.card point.Basis = 1 := Fintype.card_eq_one_iff.2 ⟨(fun _ => (), fun _ => (), ()), fun _ => rfl⟩
    simp [mass, this]
  · simp [Reprogram.probe, after, Tree.Caps]
  · exact ruleControls.1
end Quantum.ReprogramWit
