import Sylvanite.Spec.Claims.Call
import Sylvanite.TCB.Traces.Sum
/-! The calls of Proof/Leak/Sum.lean under the claim ct. Written by tools/gen/claim_calls.py. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open sylvanite_core sylvanite_core.Shipped Aeneas.Std
namespace Sylvanite.Leak.Sum

noncomputable def callsSum : List Claim.Calls := [
  -- server
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := api.Server)
    (fun s => sum.server s)
    (shapeServer)
    (fun _ => ())
    (fun s => Of.sylvanite_core.sum.server.tr s)
    (fun s => Of.sylvanite_core.sum.server.sim s)
    (some fun s => [])⟩,
  -- evaluator
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := api.Evaluator)
    (fun s => sum.evaluator s)
    (shapeEvaluator)
    (fun _ => ())
    (fun s => Of.sylvanite_core.sum.evaluator.tr s)
    (fun s => Of.sylvanite_core.sum.evaluator.sim s)
    (some fun s => [])⟩,
  -- same
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := Array U64 8#usize × Array U64 8#usize)
    (fun (a, b) => sum.same a b)
    (fun _ => ())
    (id)
    (fun (a, b) => Of.sylvanite_core.sum.same.tr a b)
    (fun (a, b) => Of.sylvanite_core.sum.same.sim a b)
    (some fun (a, b) => [[(decide (a.val = b.val)).toNat]])⟩]

end Sylvanite.Leak.Sum
