import Meta.Instrument
import Meta.Simulate
import Sylvanite.Spec.Lemmas.Traced.FwdMore
import Sylvanite.TCB.Traces.Sims
import Sylvanite.Spec.Traced.Views
import Sylvanite.TCB.Traces.SchemeShape
import Sylvanite.Gen.Scheme
/-! The traces and simulators of scheme.rs in code/core. -/
open sylvanite_core sylvanite_core.Shipped Aeneas.Std
namespace Sylvanite.Leak
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
instrument_all
simulate scheme.blind_with scheme.generate_with scheme.code_of scheme.known
  scheme.Plain.Insts.Sylvanite_coreSchemeSchemePublicKeySessionServerEvaluator

end Sylvanite.Leak
