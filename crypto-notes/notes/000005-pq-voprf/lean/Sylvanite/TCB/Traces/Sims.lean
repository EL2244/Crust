import Meta.Simulate
import Sylvanite.TCB.Traces.Core
/-! The simulators of the entry points of code/core. -/
open sylvanite_core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
simulate Perm.keccak_rs Hasher.sponge_rs
simulate api.derive_seed api.PublicKey.blind api.PublicKey.finalize api.PublicKey.finalize_one
simulate api.Session.erase api.Server.generate api.Server.from_seed api.Server.load
simulate api.Server.public_key api.Server.to_bytes api.Server.key_ref api.Server.evaluation_key
simulate api.Server.erase api.Server.check_public_key api.Server.blind_evaluate api.Server.evaluate
simulate api.Evaluator.load api.Evaluator.evaluate api.Evaluator.verify api.Evaluator.erase
simulate api.Server.from_seed_expecting api.same_bytes
simulate api.Server.skip_fault_check api.Evaluator.key_ref
simulate api.PublicKey.shorten api.PublicKey.from_short
simulate_given server.verify_request in server.blind_evaluate api.Server.blind_evaluate

/-- The simulators of the library's SHAKE256. -/
noncomputable def Sylvanite.Leak.Of.shake.sim :=
  @Of.sylvanite_core.Hasher.sponge_rs.sim Perm.keccak_rs Of.sylvanite_core.Perm.keccak_rs.tr
    Of.sylvanite_core.Perm.keccak_rs.sim
