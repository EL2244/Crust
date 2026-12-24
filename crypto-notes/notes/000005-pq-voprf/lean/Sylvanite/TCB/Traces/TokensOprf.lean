import Meta.Simulate
import Sylvanite.Spec.Traced.Tokens
/-! The simulators of serve.rs and engine.rs in code/tokens, which call the OPRF. -/
open sylvanite_tokens sylvanite_core.Shipped Aeneas.Std
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
simulate serve.answer serve.admit engine.perform engine.inner engine.new engine.begin engine.resume
