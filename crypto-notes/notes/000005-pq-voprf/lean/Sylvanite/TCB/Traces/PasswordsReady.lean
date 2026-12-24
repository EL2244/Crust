import Meta.Instrument
import Meta.Simulate
import Sylvanite.Spec.Traced.PasswordsLimit
import Sylvanite.Gen.Pw.Ready
/-! The trace and the simulator of ready.rs in code/pw. -/
open sylvanite_pw sylvanite_core.Shipped Aeneas.Std
namespace Sylvanite.Leak.Pw
instrument_all
simulate ready.ready
end Sylvanite.Leak.Pw
