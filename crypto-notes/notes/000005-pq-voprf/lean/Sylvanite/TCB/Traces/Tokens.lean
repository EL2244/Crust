import Meta.Instrument
import Meta.Simulate
import Sylvanite.Spec.Traced.Schemes
import Sylvanite.Gen.Tokens.Engine
import Sylvanite.Gen.Tokens.Error
import Sylvanite.Gen.Tokens.Lists
import Sylvanite.Gen.Tokens.Serve
import Sylvanite.Gen.Tokens.Spent
/-!
The traces of engine.rs, lists.rs, serve.rs and spent.rs in code/tokens and of what they use, and the simulators of
functions that do not call the OPRF.
-/
open sylvanite_tokens sylvanite_core.Shipped Aeneas.Std
namespace Sylvanite.Leak.Tokens
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
instrument_all
simulate mac.mac mac.check sha256.sha256 b64.encode b64.decode origin.offer origin.check auth.write_credential
  record.write_wallet record.read_wallet machine.step

end Sylvanite.Leak.Tokens
