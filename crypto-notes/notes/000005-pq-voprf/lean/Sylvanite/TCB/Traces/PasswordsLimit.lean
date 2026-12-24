import Meta.Instrument
import Meta.Simulate
import Sylvanite.TCB.Traces.PasswordsHost
import Sylvanite.TCB.Traces.AppsDecl
import Sylvanite.Gen.Pw.Limit
/-! The traces and simulators of limit.rs in code/pw. -/
open sylvanite_pw sylvanite_core.Shipped Aeneas.Std
namespace Sylvanite.Leak.Pw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
instrument_all
simulate limit.enrolled limit.verified
end Sylvanite.Leak.Pw
