import Meta.Instrument
import Meta.Simulate
import Sylvanite.Spec.Lemmas.Traced.FwdMore
import Sylvanite.TCB.Traces.Sims
import Sylvanite.Gen.Pw.Harden
import Sylvanite.Gen.Pw.Host
import Sylvanite.Gen.Pw.T.Vault
/-! The traces of harden.rs and host.rs in code/pw, and the simulators of the entry points of harden.rs. -/
open sylvanite_pw sylvanite_core.Shipped Aeneas.Std
namespace Sylvanite.Leak.Pw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
instrument_all
simulate harden.serve harden.enrol harden.rekey harden.verify
  harden.enrolled harden.verified

end Sylvanite.Leak.Pw
