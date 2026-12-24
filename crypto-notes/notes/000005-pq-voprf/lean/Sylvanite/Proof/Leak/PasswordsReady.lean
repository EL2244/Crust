import Sylvanite.TCB.Traces.PasswordsReady
import Sylvanite.Proof.Leak.PasswordsLimit
import Sylvanite.Gen.Pw.Ready
/-! The traces of ready.rs, which the client machines share. -/
open sylvanite_pw sylvanite_core.Shipped Aeneas.Std
namespace Sylvanite.Leak.Pw
declass 32 ready.ready
end Sylvanite.Leak.Pw
