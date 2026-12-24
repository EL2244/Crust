import Aggregate.Circuit.Statement.Fidelity.Context
import Aggregate.Circuit.Statement.Fidelity.ModRecorder
import Aggregate.Kernel.Proof.RowsDefs
import Aggregate.Outer.Statement.BaseField
import Aggregate.Outer.Statement.Rounds
/-! # The test on rows, for data that agree with a list -/
open Aggregate.Iop.Mod.Fidelity

namespace Aggregate.Iop.Fidelity.Kernel

open Aggregate.Iop.Fidelity.Tie

/-- Each file that is read and agrees with the data passes the test on rows for the system `byte`. -/
def Tied (D : Dat) (byte : ℕ) : Prop :=
  ∀ (bytes : List UInt8) (L : Terms), Tie.read bytes = some L → D.agrees L = true →
    Mod.Fidelity.Tie.tie byte bytes D.cert (All.recording ops Q.limb byte) = true

end Aggregate.Iop.Fidelity.Kernel
