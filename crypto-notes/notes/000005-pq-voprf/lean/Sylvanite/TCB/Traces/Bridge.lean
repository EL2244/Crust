import Meta.Instrument
import Meta.Simulate
import Sylvanite.Spec.Traced.Schemes
import Sylvanite.Gen.Bridge.Ops
/-! The traces of ops.rs in code/bridge, and the simulators of its entry points. -/
open sylvanite_bridge sylvanite_core sylvanite_core.Shipped Aeneas.Std
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
instrument_all
simulate ops.blind ops.finalize ops.generate ops.server ops.blind_evaluate ops.evaluator ops.evaluate ops.free ops.validate
