import Sylvanite.Spec.Claims.Call
import Sylvanite.Spec.Traced.Says.Bridge
import Sylvanite.Spec.Traced.Bridge
/-! The calls of Proof/Leak/Bridge.lean under the claim ct. Written by tools/gen/claim_calls.py. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open sylvanite_bridge sylvanite_core sylvanite_core.Shipped Aeneas.Std
namespace Sylvanite.Leak.Plain.Bridge

noncomputable def calls : List Claim.Calls := [
  -- blind
  ⟨fun (i : Other × Rand) => let o := i.1; let p := i.2; Claim.Call.mk (X := handles.Table (Object o) × p.Self × Slice (alloc.vec.Vec U8))
    (fun (t, r, b) => ops.blind inst p.inst t r b)
    (fun (t, r, b) => (table o t, mapS lenV b))
    (fun r => (okView lens r.1, table o r.2.1))
    (fun (t, r, b) => Of.sylvanite_bridge.ops.blind.tr inst traces p.inst p.d t r b)
    (fun (t, r, b) => Of.sylvanite_bridge.ops.blind.sim inst traces sims p.inst p.d p.sd t r b)
    (some fun (t, r, b) => Says.Bridge.blind p r t b)⟩,
  -- finalize
  ⟨fun (o : Other) => Claim.Call.mk (X := handles.Table (Object o) × Slice (alloc.vec.Vec U8))
    (fun (t, b) => ops.finalize inst t b)
    (fun (t, b) => (table o t, b))
    (fun r => (okView lens r.1, table o r.2))
    (fun (t, b) => Of.sylvanite_bridge.ops.finalize.tr inst traces t b)
    (fun (t, b) => Of.sylvanite_bridge.ops.finalize.sim inst traces sims t b)
    (some fun (t, b) => Says.Bridge.finalize t b)⟩,
  -- generate
  ⟨fun (p : Rand) => Claim.Call.mk (X := p.Self × Slice (alloc.vec.Vec U8))
    (fun (r, b) => ops.generate inst p.inst r b)
    (fun (r, b) => b)
    (fun r => okView lens r.1)
    (fun (r, b) => Of.sylvanite_bridge.ops.generate.tr inst traces p.inst p.d r b)
    (fun (r, b) => Of.sylvanite_bridge.ops.generate.sim inst traces sims p.inst p.d p.sd r b)
    (some fun (r, b) => Says.Bridge.generate p r b)⟩,
  -- server
  ⟨fun (o : Other) => Claim.Call.mk (X := handles.Table (Object o) × Slice (alloc.vec.Vec U8))
    (fun (t, b) => ops.server inst t b)
    (fun (t, b) => (table o t, mapS lenV b))
    (fun r => (okView lens r.1, slots o r.2))
    (fun (t, b) => Of.sylvanite_bridge.ops.server.tr inst traces t b)
    (fun (t, b) => Of.sylvanite_bridge.ops.server.sim inst traces sims t b)
    (some fun (t, b) => Says.Bridge.server b)⟩,
  -- blind_evaluate
  ⟨fun (o : Other) => Claim.Call.mk (X := handles.Table (Object o) × Slice (alloc.vec.Vec U8))
    (fun (t, b) => ops.blind_evaluate inst t b)
    (fun (t, b) => (table o t, b))
    (okView lens)
    (fun (t, b) => Of.sylvanite_bridge.ops.blind_evaluate.tr inst traces t b)
    (fun (t, b) => Of.sylvanite_bridge.ops.blind_evaluate.sim inst traces sims t b)
    (some fun (t, b) => Says.Bridge.blindEvaluate t b)⟩,
  -- evaluator
  ⟨fun (o : Other) => Claim.Call.mk (X := handles.Table (Object o) × Slice (alloc.vec.Vec U8))
    (fun (t, b) => ops.evaluator inst t b)
    (fun (t, b) => (table o t, mapS lenV b))
    (fun r => (okView lens r.1, slots o r.2))
    (fun (t, b) => Of.sylvanite_bridge.ops.evaluator.tr inst traces t b)
    (fun (t, b) => Of.sylvanite_bridge.ops.evaluator.sim inst traces sims t b)
    (some fun (t, b) => Says.Bridge.evaluator b)⟩,
  -- evaluate
  ⟨fun (o : Other) => Claim.Call.mk (X := handles.Table (Object o) × Slice (alloc.vec.Vec U8))
    (fun (t, b) => ops.evaluate inst t b)
    (fun (t, b) => (table o t, mapS lenV b))
    (okView lens)
    (fun (t, b) => Of.sylvanite_bridge.ops.evaluate.tr inst traces t b)
    (fun (t, b) => Of.sylvanite_bridge.ops.evaluate.sim inst traces sims t b)
    (some fun (t, b) => Says.Bridge.evaluate t b)⟩,
  -- free
  ⟨fun (o : Other) => Claim.Call.mk (X := handles.Table (Object o) × Slice (alloc.vec.Vec U8))
    (fun (t, b) => ops.free t b)
    (fun (t, b) => (table o t, b))
    (fun r => (r.1, table o r.2))
    (fun (t, b) => Of.sylvanite_bridge.ops.free.tr t b)
    (fun (t, b) => Of.sylvanite_bridge.ops.free.sim t b)
    (some fun (t, b) => Says.Bridge.free b)⟩,
  -- validate
  ⟨fun (o : Other) => Claim.Call.mk (X := handles.Table (Object o) × Slice (alloc.vec.Vec U8))
    (fun (t, b) => ops.validate inst t b)
    (fun (t, b) => (table o t, b))
    (fun r => (r.1, table o r.2))
    (fun (t, b) => Of.sylvanite_bridge.ops.validate.tr inst traces t b)
    (fun (t, b) => Of.sylvanite_bridge.ops.validate.sim inst traces sims t b)
    (some fun (t, b) => Says.Bridge.validate b)⟩]

end Sylvanite.Leak.Plain.Bridge
