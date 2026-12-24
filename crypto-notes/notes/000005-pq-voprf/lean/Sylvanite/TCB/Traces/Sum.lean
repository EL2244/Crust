import Meta.Instrument
import Meta.Simulate
import Sylvanite.Spec.Traced.Schemes
import Sylvanite.Gen.Sum
/-! The traces and simulators of sum.rs in code/core. -/
open sylvanite_core sylvanite_core.Shipped Aeneas.Std
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
instrument_all
simulate sum.server sum.evaluator sum.same
