import Sylvanite.Spec.Claims.Call
import Sylvanite.Spec.Lemmas.Traced.FwdMore
import Sylvanite.TCB.Traces.Sims
import Sylvanite.Spec.Traced.Views
/-! The calls of Proof/Leak/ConstantTime.lean under the claim ct. Written by tools/gen/claim_calls.py. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open sylvanite_core Aeneas.Std Shipped
namespace Sylvanite.Leak.Api

noncomputable def calls : List Claim.Calls := [
  -- derive_seed
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := U8 × Slice U8 × Slice U8)
    (fun (id, m, l) => api.derive_seed id m l)
    (fun (id, m, l) => (lenS m, lenS l))
    (okView fun _ => ())
    (fun (id, m, l) => Of.sylvanite_core.api.derive_seed.tr Of.shake.tr id m l)
    (fun (id, m, l) => Of.sylvanite_core.api.derive_seed.sim Of.shake.tr Of.shake.sim id m l)
    none⟩,
  -- blind
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := api.PublicKey × alloc.vec.Vec (alloc.vec.Vec U8) × Slice U8 × Array U8 num(digestBytes)#usize)
    (fun (k, xs, info, rnd) => api.PublicKey.blind k xs info rnd)
    (fun (k, xs, info, rnd) => (shapePublic k, lens xs, lenS info))
    (okView fun r => (lenV r.1, shapeSession r.2))
    (fun (k, xs, info, rnd) => Of.sylvanite_core.api.PublicKey.blind.tr Of.shake.tr k xs info rnd)
    (fun (k, xs, info, rnd) => Of.sylvanite_core.api.PublicKey.blind.sim Of.shake.tr Of.shake.sim k xs info rnd)
    none⟩,
  -- finalize
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := api.PublicKey × api.Session × Slice U8)
    (fun (k, s, r) => api.PublicKey.finalize k s r)
    (fun (k, s, r) => (shapePublic k, shapeSession s, r))
    (fun r => (okView lenV r.1, shapeSession r.2))
    (fun (k, s, r) => Of.sylvanite_core.api.PublicKey.finalize.tr Of.shake.tr k s r)
    (fun (k, s, r) => Of.sylvanite_core.api.PublicKey.finalize.sim Of.shake.tr Of.shake.sim k s r)
    none⟩,
  -- finalize_one
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := api.PublicKey × api.Session × Slice U8)
    (fun (k, s, r) => api.PublicKey.finalize_one k s r)
    (fun (k, s, r) => (shapePublic k, shapeSession s, r))
    (fun r => (okView (fun _ => ()) r.1, shapeSession r.2))
    (fun (k, s, r) => Of.sylvanite_core.api.PublicKey.finalize_one.tr Of.shake.tr k s r)
    (fun (k, s, r) => Of.sylvanite_core.api.PublicKey.finalize_one.sim Of.shake.tr Of.shake.sim k s r)
    none⟩,
  -- session_erase
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := api.Session)
    (fun s => api.Session.erase s)
    (fun s => shapeSession s)
    (shapeSession)
    (fun s => Of.sylvanite_core.api.Session.erase.tr s)
    (fun s => Of.sylvanite_core.api.Session.erase.sim s)
    none⟩,
  -- generate
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := U8 × Array U8 num(digestBytes)#usize)
    (fun (id, seed) => api.Server.generate id seed)
    (fun (id, seed) => id)
    (okView fun r => (loadedServer r.1, lenV r.2))
    (fun (id, seed) => Of.sylvanite_core.api.Server.generate.tr Of.shake.tr id seed)
    (fun (id, seed) => Of.sylvanite_core.api.Server.generate.sim Of.shake.tr Of.shake.sim id seed)
    none⟩,
  -- from_seed
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := U8 × Array U8 num(digestBytes)#usize)
    (fun (id, seed) => api.Server.from_seed id seed)
    (fun (id, seed) => id)
    (okView fun r => (loadedServer r.1, lenV r.2))
    (fun (id, seed) => Of.sylvanite_core.api.Server.from_seed.tr Of.shake.tr id seed)
    (fun (id, seed) => Of.sylvanite_core.api.Server.from_seed.sim Of.shake.tr Of.shake.sim id seed)
    none⟩,
  -- load
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := U8 × Slice U8)
    (fun (id, sk) => api.Server.load id sk)
    (fun (id, sk) => (id, lenS sk))
    (okView loadedServer)
    (fun (id, sk) => Of.sylvanite_core.api.Server.load.tr Of.shake.tr id sk)
    (fun (id, sk) => Of.sylvanite_core.api.Server.load.sim Of.shake.tr Of.shake.sim id sk)
    none⟩,
  -- public_key
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := api.Server)
    (fun s => api.Server.public_key s)
    (fun s => shapeServer s)
    (okView lenV)
    (fun s => Of.sylvanite_core.api.Server.public_key.tr Of.shake.tr s)
    (fun s => Of.sylvanite_core.api.Server.public_key.sim Of.shake.tr Of.shake.sim s)
    none⟩,
  -- to_bytes
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := api.Server)
    (fun s => api.Server.to_bytes s)
    (fun s => shapeServer s)
    (lenV)
    (fun s => Of.sylvanite_core.api.Server.to_bytes.tr s)
    (fun s => Of.sylvanite_core.api.Server.to_bytes.sim s)
    none⟩,
  -- key_ref
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := api.Server)
    (fun s => api.Server.key_ref s)
    (fun s => shapeServer s)
    (fun _ => ())
    (fun s => Of.sylvanite_core.api.Server.key_ref.tr s)
    (fun s => Of.sylvanite_core.api.Server.key_ref.sim s)
    none⟩,
  -- evaluation_key
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := api.Server)
    (fun s => api.Server.evaluation_key s)
    (fun s => shapeServer s)
    (lenV)
    (fun s => Of.sylvanite_core.api.Server.evaluation_key.tr s)
    (fun s => Of.sylvanite_core.api.Server.evaluation_key.sim s)
    none⟩,
  -- server_erase
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := api.Server)
    (fun s => api.Server.erase s)
    (fun s => shapeServer s)
    (shapeServer)
    (fun s => Of.sylvanite_core.api.Server.erase.tr s)
    (fun s => Of.sylvanite_core.api.Server.erase.sim s)
    none⟩,
  -- check_public_key
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := api.Server × Slice U8)
    (fun (s, pk) => api.Server.check_public_key s pk)
    (fun (s, pk) => (shapeServer s, pk))
    (okView fun _ => ())
    (fun (s, pk) => Of.sylvanite_core.api.Server.check_public_key.tr Of.shake.tr s pk)
    (fun (s, pk) => Of.sylvanite_core.api.Server.check_public_key.sim Of.shake.tr Of.shake.sim s pk)
    none⟩,
  -- blind_evaluate
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := api.Server × Slice U8 × Slice U8)
    (fun (s, req, info) => api.Server.blind_evaluate s req info)
    (fun (s, req, info) => (viewServer s, req, info))
    (okView lenV)
    (fun (s, req, info) => Of.sylvanite_core.api.Server.blind_evaluate.tr Of.shake.tr s req info)
    (fun (s, req, info) => Of.sylvanite_core.api.Server.blind_evaluate.sim Of.shake.tr Of.shake.sim s req info)
    none⟩,
  -- evaluate
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := api.Server × Slice U8 × Slice U8)
    (fun (s, x, info) => api.Server.evaluate s x info)
    (fun (s, x, info) => (shapeServer s, lenS x, lenS info))
    (okView fun _ => ())
    (fun (s, x, info) => Of.sylvanite_core.api.Server.evaluate.tr Of.shake.tr s x info)
    (fun (s, x, info) => Of.sylvanite_core.api.Server.evaluate.sim Of.shake.tr Of.shake.sim s x info)
    none⟩,
  -- evaluator_load
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := U8 × Slice U8)
    (fun (id, ek) => api.Evaluator.load id ek)
    (fun (id, ek) => (id, lenS ek))
    (okView shapeEvaluator)
    (fun (id, ek) => Of.sylvanite_core.api.Evaluator.load.tr id ek)
    (fun (id, ek) => Of.sylvanite_core.api.Evaluator.load.sim id ek)
    none⟩,
  -- evaluator_evaluate
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := api.Evaluator × Slice U8 × Slice U8)
    (fun (s, x, info) => api.Evaluator.evaluate s x info)
    (fun (s, x, info) => (shapeEvaluator s, lenS x, lenS info))
    (okView fun _ => ())
    (fun (s, x, info) => Of.sylvanite_core.api.Evaluator.evaluate.tr Of.shake.tr s x info)
    (fun (s, x, info) => Of.sylvanite_core.api.Evaluator.evaluate.sim Of.shake.tr Of.shake.sim s x info)
    none⟩,
  -- evaluator_verify
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := api.Evaluator × Slice U8 × Slice U8 × Slice U8)
    (fun (s, x, info, o) => api.Evaluator.verify s x info o)
    (fun (s, x, info, o) => (shapeEvaluator s, lenS x, lenS info, lenS o))
    (id)
    (fun (s, x, info, o) => Of.sylvanite_core.api.Evaluator.verify.tr Of.shake.tr s x info o)
    (fun (s, x, info, o) => Of.sylvanite_core.api.Evaluator.verify.sim Of.shake.tr Of.shake.sim s x info o)
    none⟩,
  -- evaluator_erase
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := api.Evaluator)
    (fun s => api.Evaluator.erase s)
    (fun s => shapeEvaluator s)
    (shapeEvaluator)
    (fun s => Of.sylvanite_core.api.Evaluator.erase.tr s)
    (fun s => Of.sylvanite_core.api.Evaluator.erase.sim s)
    none⟩,
  -- from_seed_expecting
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := U8 × Array U8 num(digestBytes)#usize × Array U8 num(digestBytes + 1)#usize)
    (fun (id, seed, r) => api.Server.from_seed_expecting id seed r)
    (fun (id, seed, r) => id)
    (okView fun r => (loadedServer r.1, lenV r.2))
    (fun (id, seed, r) => Of.sylvanite_core.api.Server.from_seed_expecting.tr Of.shake.tr id seed r)
    (fun (id, seed, r) => Of.sylvanite_core.api.Server.from_seed_expecting.sim Of.shake.tr Of.shake.sim id seed r)
    none⟩,
  -- same_bytes
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := Slice U8 × Slice U8)
    (fun (a, b) => api.same_bytes a b)
    (fun (a, b) => (lenS a, lenS b))
    (id)
    (fun (a, b) => Of.sylvanite_core.api.same_bytes.tr a b)
    (fun (a, b) => Of.sylvanite_core.api.same_bytes.sim a b)
    none⟩,
  -- skip_fault_check
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := api.Server)
    (fun s => api.Server.skip_fault_check s)
    (fun s => shapeServer s)
    (shapeServer)
    (fun s => Of.sylvanite_core.api.Server.skip_fault_check.tr s)
    (fun s => Of.sylvanite_core.api.Server.skip_fault_check.sim s)
    none⟩,
  -- evaluator_key_ref
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := api.Evaluator)
    (fun s => api.Evaluator.key_ref s)
    (fun s => shapeEvaluator s)
    (fun _ => ())
    (fun s => Of.sylvanite_core.api.Evaluator.key_ref.tr s)
    (fun s => Of.sylvanite_core.api.Evaluator.key_ref.sim s)
    none⟩]

end Sylvanite.Leak.Api
