import Sylvanite.TCB.Traces.Sum
import Meta.Fwd
import Sylvanite.Gen.Sum
/-! The check value of sum.rs. Of the keys only the tables of the suite, lengths and flags are public. -/
open sylvanite_core sylvanite_core.Shipped Aeneas.Std
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
namespace Sylvanite.Leak.Sum
sim_theorem server : Simulates (X := api.Server)
  (shapeServer)
  (fun s => sum.server s)
  (fun s => Of.sylvanite_core.sum.server.tr s)
  (fun s => Of.sylvanite_core.sum.server.sim s)
sim_theorem evaluator : Simulates (X := api.Evaluator)
  (shapeEvaluator)
  (fun s => sum.evaluator s)
  (fun s => Of.sylvanite_core.sum.evaluator.tr s)
  (fun s => Of.sylvanite_core.sum.evaluator.sim s)
sim_theorem same : SimulatesTo (X := Array U64 8#usize × Array U64 8#usize)
  (fun _ => ())
  (id)
  (fun (a, b) => sum.same a b)
  (fun (a, b) => Of.sylvanite_core.sum.same.tr a b)
  (fun (a, b) => Of.sylvanite_core.sum.same.sim a b)
end Sylvanite.Leak.Sum
