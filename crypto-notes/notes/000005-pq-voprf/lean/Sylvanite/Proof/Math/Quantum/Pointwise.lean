import Sylvanite.Proof.Math.Final.AverageRom
import Sylvanite.Spec.Final.Quantum
/-! The quantum random-oracle model is an average over fixed functions. -/
namespace Sylvanite.Final
open Quantum

theorem Model.Pointwise.qrom {Q : Type} (R : Q → Type) [DecidableEq Q] [∀ q, Fintype (R q)]
    [∀ q, Nonempty (R q)] (M : Reg Q) : (qrom R M).Pointwise fun _ => True :=
  Model.Pointwise.extend _ _ _ Model.Pointwise.rom

end Sylvanite.Final
