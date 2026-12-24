import Meta.Hide
import Sylvanite.TCB.Traces.Core
/-! The traces of the verifiers under hidden dictionaries: `Of.f.hide`. -/
open sylvanite_core
set_option maxHeartbeats 0
set_option maxRecDepth 100000
hide_theorems api.PublicKey.validate api.PublicKey.validate_any api.PublicKey.from_short api.parse_ref
  keygen.shorten keygen.load_short server.verify_request
