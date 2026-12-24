import Meta.Fwd
import Meta.Simulate
import Meta.Instrument
import Sylvanite.TCB.Traces.AnyPerm
import Sylvanite.TCB.Traces.Bridge
import Sylvanite.TCB.Traces.Decl
import Sylvanite.TCB.Traces.PasswordsHost
import Sylvanite.TCB.Traces.TokensOprf
/-! Each call of api.rs that handles a secret, with SHAKE256 as the code computes it: its trace is computed from the
public view of its arguments and the values that it declassifies. -/
open sylvanite_core Aeneas.Std Shipped
namespace Sylvanite.Leak.Api
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false

sim_theorem derive_seed : SimulatesTo (X := U8 × Slice U8 × Slice U8)
  (fun (id, m, l) => (lenS m, lenS l))
  (okView fun _ => ())
  (fun (id, m, l) => api.derive_seed id m l)
  (fun (id, m, l) => Of.sylvanite_core.api.derive_seed.tr Of.shake.tr id m l)
  (fun (id, m, l) => Of.sylvanite_core.api.derive_seed.sim Of.shake.tr Of.shake.sim id m l)

sim_theorem blind : SimulatesTo (X := api.PublicKey × alloc.vec.Vec (alloc.vec.Vec U8) × Slice U8 × Array U8 num(digestBytes)#usize)
  (fun (k, xs, info, rnd) => (shapePublic k, lens xs, lenS info))
  (okView fun r => (lenV r.1, shapeSession r.2))
  (fun (k, xs, info, rnd) => api.PublicKey.blind k xs info rnd)
  (fun (k, xs, info, rnd) => Of.sylvanite_core.api.PublicKey.blind.tr Of.shake.tr k xs info rnd)
  (fun (k, xs, info, rnd) => Of.sylvanite_core.api.PublicKey.blind.sim Of.shake.tr Of.shake.sim k xs info rnd)

sim_theorem finalize : SimulatesTo (X := api.PublicKey × api.Session × Slice U8)
  (fun (k, s, r) => (shapePublic k, shapeSession s, r))
  (fun r => (okView lenV r.1, shapeSession r.2))
  (fun (k, s, r) => api.PublicKey.finalize k s r)
  (fun (k, s, r) => Of.sylvanite_core.api.PublicKey.finalize.tr Of.shake.tr k s r)
  (fun (k, s, r) => Of.sylvanite_core.api.PublicKey.finalize.sim Of.shake.tr Of.shake.sim k s r)

sim_theorem finalize_one : SimulatesTo (X := api.PublicKey × api.Session × Slice U8)
  (fun (k, s, r) => (shapePublic k, shapeSession s, r))
  (fun r => (okView (fun _ => ()) r.1, shapeSession r.2))
  (fun (k, s, r) => api.PublicKey.finalize_one k s r)
  (fun (k, s, r) => Of.sylvanite_core.api.PublicKey.finalize_one.tr Of.shake.tr k s r)
  (fun (k, s, r) => Of.sylvanite_core.api.PublicKey.finalize_one.sim Of.shake.tr Of.shake.sim k s r)

sim_theorem session_erase : SimulatesTo (X := api.Session)
  (fun s => shapeSession s)
  (shapeSession)
  (fun s => api.Session.erase s)
  (fun s => Of.sylvanite_core.api.Session.erase.tr s)
  (fun s => Of.sylvanite_core.api.Session.erase.sim s)

sim_theorem generate : SimulatesTo (X := U8 × Array U8 num(digestBytes)#usize)
  (fun (id, seed) => id)
  (okView fun r => (loadedServer r.1, lenV r.2))
  (fun (id, seed) => api.Server.generate id seed)
  (fun (id, seed) => Of.sylvanite_core.api.Server.generate.tr Of.shake.tr id seed)
  (fun (id, seed) => Of.sylvanite_core.api.Server.generate.sim Of.shake.tr Of.shake.sim id seed)

sim_theorem from_seed : SimulatesTo (X := U8 × Array U8 num(digestBytes)#usize)
  (fun (id, seed) => id)
  (okView fun r => (loadedServer r.1, lenV r.2))
  (fun (id, seed) => api.Server.from_seed id seed)
  (fun (id, seed) => Of.sylvanite_core.api.Server.from_seed.tr Of.shake.tr id seed)
  (fun (id, seed) => Of.sylvanite_core.api.Server.from_seed.sim Of.shake.tr Of.shake.sim id seed)

sim_theorem load : SimulatesTo (X := U8 × Slice U8)
  (fun (id, sk) => (id, lenS sk))
  (okView loadedServer)
  (fun (id, sk) => api.Server.load id sk)
  (fun (id, sk) => Of.sylvanite_core.api.Server.load.tr Of.shake.tr id sk)
  (fun (id, sk) => Of.sylvanite_core.api.Server.load.sim Of.shake.tr Of.shake.sim id sk)

sim_theorem public_key : SimulatesTo (X := api.Server)
  (fun s => shapeServer s)
  (okView lenV)
  (fun s => api.Server.public_key s)
  (fun s => Of.sylvanite_core.api.Server.public_key.tr Of.shake.tr s)
  (fun s => Of.sylvanite_core.api.Server.public_key.sim Of.shake.tr Of.shake.sim s)

sim_theorem to_bytes : SimulatesTo (X := api.Server)
  (fun s => shapeServer s)
  (lenV)
  (fun s => api.Server.to_bytes s)
  (fun s => Of.sylvanite_core.api.Server.to_bytes.tr s)
  (fun s => Of.sylvanite_core.api.Server.to_bytes.sim s)

sim_theorem key_ref : Simulates (X := api.Server)
  (fun s => shapeServer s)
  (fun s => api.Server.key_ref s)
  (fun s => Of.sylvanite_core.api.Server.key_ref.tr s)
  (fun s => Of.sylvanite_core.api.Server.key_ref.sim s)

sim_theorem evaluation_key : SimulatesTo (X := api.Server)
  (fun s => shapeServer s)
  (lenV)
  (fun s => api.Server.evaluation_key s)
  (fun s => Of.sylvanite_core.api.Server.evaluation_key.tr s)
  (fun s => Of.sylvanite_core.api.Server.evaluation_key.sim s)

sim_theorem server_erase : SimulatesTo (X := api.Server)
  (fun s => shapeServer s)
  (shapeServer)
  (fun s => api.Server.erase s)
  (fun s => Of.sylvanite_core.api.Server.erase.tr s)
  (fun s => Of.sylvanite_core.api.Server.erase.sim s)

sim_theorem check_public_key : SimulatesTo (X := api.Server × Slice U8)
  (fun (s, pk) => (shapeServer s, pk))
  (okView fun _ => ())
  (fun (s, pk) => api.Server.check_public_key s pk)
  (fun (s, pk) => Of.sylvanite_core.api.Server.check_public_key.tr Of.shake.tr s pk)
  (fun (s, pk) => Of.sylvanite_core.api.Server.check_public_key.sim Of.shake.tr Of.shake.sim s pk)

sim_theorem blind_evaluate : SimulatesTo (X := api.Server × Slice U8 × Slice U8)
  (fun (s, req, info) => (viewServer s, req, info))
  (okView lenV)
  (fun (s, req, info) => api.Server.blind_evaluate s req info)
  (fun (s, req, info) => Of.sylvanite_core.api.Server.blind_evaluate.tr Of.shake.tr s req info)
  (fun (s, req, info) => Of.sylvanite_core.api.Server.blind_evaluate.sim Of.shake.tr Of.shake.sim s req info)

sim_theorem evaluate : SimulatesTo (X := api.Server × Slice U8 × Slice U8)
  (fun (s, x, info) => (shapeServer s, lenS x, lenS info))
  (okView fun _ => ())
  (fun (s, x, info) => api.Server.evaluate s x info)
  (fun (s, x, info) => Of.sylvanite_core.api.Server.evaluate.tr Of.shake.tr s x info)
  (fun (s, x, info) => Of.sylvanite_core.api.Server.evaluate.sim Of.shake.tr Of.shake.sim s x info)

sim_theorem evaluator_load : SimulatesTo (X := U8 × Slice U8)
  (fun (id, ek) => (id, lenS ek))
  (okView shapeEvaluator)
  (fun (id, ek) => api.Evaluator.load id ek)
  (fun (id, ek) => Of.sylvanite_core.api.Evaluator.load.tr id ek)
  (fun (id, ek) => Of.sylvanite_core.api.Evaluator.load.sim id ek)

sim_theorem evaluator_evaluate : SimulatesTo (X := api.Evaluator × Slice U8 × Slice U8)
  (fun (s, x, info) => (shapeEvaluator s, lenS x, lenS info))
  (okView fun _ => ())
  (fun (s, x, info) => api.Evaluator.evaluate s x info)
  (fun (s, x, info) => Of.sylvanite_core.api.Evaluator.evaluate.tr Of.shake.tr s x info)
  (fun (s, x, info) => Of.sylvanite_core.api.Evaluator.evaluate.sim Of.shake.tr Of.shake.sim s x info)

sim_theorem evaluator_verify : SimulatesTo (X := api.Evaluator × Slice U8 × Slice U8 × Slice U8)
  (fun (s, x, info, o) => (shapeEvaluator s, lenS x, lenS info, lenS o))
  (id)
  (fun (s, x, info, o) => api.Evaluator.verify s x info o)
  (fun (s, x, info, o) => Of.sylvanite_core.api.Evaluator.verify.tr Of.shake.tr s x info o)
  (fun (s, x, info, o) => Of.sylvanite_core.api.Evaluator.verify.sim Of.shake.tr Of.shake.sim s x info o)

sim_theorem evaluator_erase : SimulatesTo (X := api.Evaluator)
  (fun s => shapeEvaluator s)
  (shapeEvaluator)
  (fun s => api.Evaluator.erase s)
  (fun s => Of.sylvanite_core.api.Evaluator.erase.tr s)
  (fun s => Of.sylvanite_core.api.Evaluator.erase.sim s)

sim_theorem from_seed_expecting : SimulatesTo (X := U8 × Array U8 num(digestBytes)#usize × Array U8 num(digestBytes + 1)#usize)
  (fun (id, seed, r) => id)
  (okView fun r => (loadedServer r.1, lenV r.2))
  (fun (id, seed, r) => api.Server.from_seed_expecting id seed r)
  (fun (id, seed, r) => Of.sylvanite_core.api.Server.from_seed_expecting.tr Of.shake.tr id seed r)
  (fun (id, seed, r) => Of.sylvanite_core.api.Server.from_seed_expecting.sim Of.shake.tr Of.shake.sim id seed r)

sim_theorem same_bytes : SimulatesTo (X := Slice U8 × Slice U8)
  (fun (a, b) => (lenS a, lenS b))
  (id)
  (fun (a, b) => api.same_bytes a b)
  (fun (a, b) => Of.sylvanite_core.api.same_bytes.tr a b)
  (fun (a, b) => Of.sylvanite_core.api.same_bytes.sim a b)

sim_theorem skip_fault_check : SimulatesTo (X := api.Server)
  (fun s => shapeServer s)
  (shapeServer)
  (fun s => api.Server.skip_fault_check s)
  (fun s => Of.sylvanite_core.api.Server.skip_fault_check.tr s)
  (fun s => Of.sylvanite_core.api.Server.skip_fault_check.sim s)

sim_theorem evaluator_key_ref : Simulates (X := api.Evaluator)
  (fun s => shapeEvaluator s)
  (fun s => api.Evaluator.key_ref s)
  (fun s => Of.sylvanite_core.api.Evaluator.key_ref.tr s)
  (fun s => Of.sylvanite_core.api.Evaluator.key_ref.sim s)

end Sylvanite.Leak.Api
