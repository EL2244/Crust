import Meta.Instrument
import Meta.Simulate
import Sylvanite.Spec.Traced.Bridge
import Sylvanite.Gen.Bridge.Holder
/-! The traces of holder.rs in code/bridge, and the simulators of its two entry points. -/
open sylvanite_bridge sylvanite_core sylvanite_core.Shipped Aeneas.Std
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
instrument_all
simulate holder.begin holder.resume
