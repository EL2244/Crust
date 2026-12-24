import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Quantum.Proof.BuiltOwn
import Moulin.Proof.Circuit.Base1
import Moulin.Proof.Oracle.Lifted.Base
import Moulin.Proof.Shell.Base
import Moulin.Proof.Shell.Base.Via
noncomputable section
set_option linter.unusedVariables false
set_option synthInstance.checkSynthOrder false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
namespace Cost.Chain
open Classical Function Shared.Games Shared.GamesMoulin Common
open scoped ENNReal

instance : Fact (386 + 3 ≤ 131072) := ⟨by decide⟩
instance : Fact (131069 + 3 ≤ 131072) := ⟨by decide⟩
end Cost.Chain
