import Meta.Simulate
import Sylvanite.TCB.Traces.TokensCoins
import Sylvanite.Gen.Tokens.Desk
/-! The traces and simulators of desk.rs in code/tokens. -/
open sylvanite_tokens sylvanite_core.Shipped Aeneas.Std
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
instrument_all
simulate desk.open desk.answers desk.opens desk.start desk.resume desk.inner
