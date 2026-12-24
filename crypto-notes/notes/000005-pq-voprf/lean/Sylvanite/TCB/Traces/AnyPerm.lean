import Meta.Fwd
import Sylvanite.Spec.Traced.Views
import Meta.Simulate
import Sylvanite.Spec.Lemmas.Traced.FwdMore
import Sylvanite.TCB.Traces.Sims
import Sylvanite.Spec.Lemmas.Code.Keccak
/-! The simulators of the Keccak permutation give its trace, whatever the state. -/
open sylvanite_core Aeneas.Std
namespace Sylvanite.Leak
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace AnyPerm
sim_theorem f1600 : ∀ a a', F Top (keccak.f1600 a) (Of.sylvanite_core.keccak.f1600.tr a) (Of.sylvanite_core.keccak.f1600.sim a')
sim_theorem f1600x4 : ∀ a a', F Top (keccak.f1600x4 a) (Of.sylvanite_core.keccak.f1600x4.tr a)
  (Of.sylvanite_core.keccak.f1600x4.sim a')
end AnyPerm

end Sylvanite.Leak
