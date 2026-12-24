import Meta.Instrument
import Meta.Simulate
import Sylvanite.Spec.Traced.PasswordsDevice
import Sylvanite.Gen.Pw.Porter
/-! The traces and simulators of porter.rs in code/pw. -/
open sylvanite_pw sylvanite_core.Shipped Aeneas.Std
namespace Sylvanite.Leak.Pw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
instrument_all
simulate porter.begin porter.renew porter.resume porter.local
end Sylvanite.Leak.Pw
