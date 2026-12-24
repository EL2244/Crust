import Meta.Instrument
import Meta.Simulate
import Sylvanite.TCB.Traces.Refs
import Sylvanite.Spec.Traced.Schemes
/-! The simulator of the lookup of a reference. -/
open sylvanite_core sylvanite_pw sylvanite_core.Shipped Aeneas Aeneas.Std
namespace Sylvanite.Leak
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
instrument_all
simulate refs.lengths

end Sylvanite.Leak
