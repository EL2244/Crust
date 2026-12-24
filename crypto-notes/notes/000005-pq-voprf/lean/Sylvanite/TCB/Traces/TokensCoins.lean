import Meta.Simulate
import Sylvanite.Spec.Traced.TokensOprf
/-! The simulator of `engine.coins`. -/
open sylvanite_core.Shipped Aeneas.Std
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
open sylvanite_tokens in
simulate engine.coins
