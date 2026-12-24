import Sylvanite.Spec.Claims.Call
import Sylvanite.TCB.Traces.TokensCoins
/-! The calls of Proof/Leak/TokensCoins.lean under the claim ct. Written by tools/gen/claim_calls.py. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open sylvanite_core.Shipped Aeneas.Std
namespace Sylvanite.Leak.Plain.Tokens
open sylvanite_tokens Sylvanite.Leak.Tokens

noncomputable def callsCoins : List Claim.Calls := [
  -- coins
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := engine.Client Key State × machine.Action)
    (fun (c, a) => engine.coins inst c a)
    (fun (c, a) => (client c, action a))
    (id)
    (fun (c, a) => Of.sylvanite_tokens.engine.coins.tr inst traces c a)
    (fun (c, a) => Of.sylvanite_tokens.engine.coins.sim inst traces sims c a)
    (some fun (c, a) => [])⟩]

end Sylvanite.Leak.Plain.Tokens
