import Sylvanite.TCB.Traces.TokensOprf
/-! The public views of the token layer's engine, which holds the OPRF key and sessions, of its client, and of a step. -/
open sylvanite_tokens sylvanite_core.Shipped Aeneas.Std
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
namespace Sylvanite.Leak.Plain.Tokens
open Sylvanite.Leak.Tokens
def engine (e : engine.Engine Key State) := (e.code, e.key.map key, mapV state e.states, e.next, e.drawn, e.error)
def client (c : engine.Client Key State) := (c.config, c.memory, Tokens.state c.at, c.began, engine c.engine)
def step (r : machine.Action × engine.Client Key State) := (action r.1, client r.2)

end Sylvanite.Leak.Plain.Tokens
