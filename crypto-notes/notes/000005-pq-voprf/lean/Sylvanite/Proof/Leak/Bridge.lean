import Sylvanite.Spec.Traced.Bridge
import Meta.Fwd
import Sylvanite.Gen.Bridge.Codec
import Sylvanite.Gen.Bridge.Handles
import Sylvanite.Gen.Bridge.Ops
/-!
The operations of the WebAssembly module (code/bridge). Where an argument is secret, only the lengths of
all arguments are public; the code declassifies object numbers, the scheme's name and Blind's tag.
-/
open sylvanite_bridge sylvanite_core sylvanite_core.Shipped Aeneas.Std
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
namespace Sylvanite.Leak.Plain.Bridge
variable (o : Other)
sim_theorem blind : ∀ (o : Other) (p : Rand), SimulatesTo (X := handles.Table (Object o) × p.Self × Slice (alloc.vec.Vec U8))
  (fun (t, r, b) => (table o t, mapS lenV b))
  (fun r => (okView lens r.1, table o r.2.1))
  (fun (t, r, b) => ops.blind inst p.inst t r b)
  (fun (t, r, b) => Of.sylvanite_bridge.ops.blind.tr inst traces p.inst p.d t r b)
  (fun (t, r, b) => Of.sylvanite_bridge.ops.blind.sim inst traces sims p.inst p.d p.sd t r b)
sim_theorem finalize : ∀ (o : Other), SimulatesTo (X := handles.Table (Object o) × Slice (alloc.vec.Vec U8))
  (fun (t, b) => (table o t, b))
  (fun r => (okView lens r.1, table o r.2))
  (fun (t, b) => ops.finalize inst t b)
  (fun (t, b) => Of.sylvanite_bridge.ops.finalize.tr inst traces t b)
  (fun (t, b) => Of.sylvanite_bridge.ops.finalize.sim inst traces sims t b)
sim_theorem generate : ∀ (p : Rand), SimulatesTo (X := p.Self × Slice (alloc.vec.Vec U8))
  (fun (r, b) => b)
  (fun r => okView lens r.1)
  (fun (r, b) => ops.generate inst p.inst r b)
  (fun (r, b) => Of.sylvanite_bridge.ops.generate.tr inst traces p.inst p.d r b)
  (fun (r, b) => Of.sylvanite_bridge.ops.generate.sim inst traces sims p.inst p.d p.sd r b)
sim_theorem server : ∀ (o : Other), SimulatesTo (X := handles.Table (Object o) × Slice (alloc.vec.Vec U8))
  (fun (t, b) => (table o t, mapS lenV b))
  (fun r => (okView lens r.1, slots o r.2))
  (fun (t, b) => ops.server inst t b)
  (fun (t, b) => Of.sylvanite_bridge.ops.server.tr inst traces t b)
  (fun (t, b) => Of.sylvanite_bridge.ops.server.sim inst traces sims t b)
sim_theorem blind_evaluate : ∀ (o : Other), SimulatesTo (X := handles.Table (Object o) × Slice (alloc.vec.Vec U8))
  (fun (t, b) => (table o t, b))
  (okView lens)
  (fun (t, b) => ops.blind_evaluate inst t b)
  (fun (t, b) => Of.sylvanite_bridge.ops.blind_evaluate.tr inst traces t b)
  (fun (t, b) => Of.sylvanite_bridge.ops.blind_evaluate.sim inst traces sims t b)
sim_theorem evaluator : ∀ (o : Other), SimulatesTo (X := handles.Table (Object o) × Slice (alloc.vec.Vec U8))
  (fun (t, b) => (table o t, mapS lenV b))
  (fun r => (okView lens r.1, slots o r.2))
  (fun (t, b) => ops.evaluator inst t b)
  (fun (t, b) => Of.sylvanite_bridge.ops.evaluator.tr inst traces t b)
  (fun (t, b) => Of.sylvanite_bridge.ops.evaluator.sim inst traces sims t b)
sim_theorem evaluate : ∀ (o : Other), SimulatesTo (X := handles.Table (Object o) × Slice (alloc.vec.Vec U8))
  (fun (t, b) => (table o t, mapS lenV b))
  (okView lens)
  (fun (t, b) => ops.evaluate inst t b)
  (fun (t, b) => Of.sylvanite_bridge.ops.evaluate.tr inst traces t b)
  (fun (t, b) => Of.sylvanite_bridge.ops.evaluate.sim inst traces sims t b)
sim_theorem free : ∀ (o : Other), SimulatesTo (X := handles.Table (Object o) × Slice (alloc.vec.Vec U8))
  (fun (t, b) => (table o t, b))
  (fun r => (r.1, table o r.2))
  (fun (t, b) => ops.free t b)
  (fun (t, b) => Of.sylvanite_bridge.ops.free.tr t b)
  (fun (t, b) => Of.sylvanite_bridge.ops.free.sim t b)
sim_theorem validate : ∀ (o : Other), SimulatesTo (X := handles.Table (Object o) × Slice (alloc.vec.Vec U8))
  (fun (t, b) => (table o t, b))
  (fun r => (r.1, table o r.2))
  (fun (t, b) => ops.validate inst t b)
  (fun (t, b) => Of.sylvanite_bridge.ops.validate.tr inst traces t b)
  (fun (t, b) => Of.sylvanite_bridge.ops.validate.sim inst traces sims t b)
end Sylvanite.Leak.Plain.Bridge
