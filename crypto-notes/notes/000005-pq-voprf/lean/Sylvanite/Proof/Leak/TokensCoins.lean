import Sylvanite.TCB.Traces.TokensCoins
import Sylvanite.Proof.Leak.TokensOprf
/-! The numbers of random bytes that the token layer asks for. -/
open sylvanite_core.Shipped Aeneas.Std
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
namespace Sylvanite.Leak.Plain.Tokens
open sylvanite_tokens Sylvanite.Leak.Tokens
-- With the whole action in view; `coins` below has its public view.
sim_theorem coins_arm : SimulatesTo (X := engine.Client Key State × machine.Action)
  (fun (c, a) => (client c, a))
  (id)
  (fun (c, a) => engine.coins inst c a)
  (fun (c, a) => Of.sylvanite_tokens.engine.coins.tr inst traces c a)
  (fun (c, a) => Of.sylvanite_tokens.engine.coins.sim inst traces sims c a)
/-- Of the action, the simulator uses the public view only. -/
theorem coins_action (c : engine.Client Key State) {a b : machine.Action} (h : action a = action b) :
    Of.sylvanite_tokens.engine.coins.sim inst traces sims c a = Of.sylvanite_tokens.engine.coins.sim inst traces sims c b := by
  cases a <;> cases b <;> first | rfl | (simp [action] at h; done) | (simp [action] at h; subst h; rfl)
theorem of_action {W} {out : Option Usize → W} {f t} (h : SimulatesTo (X := engine.Client Key State × machine.Action)
    (fun (c, a) => (client c, a)) out f t fun (c, a) => Of.sylvanite_tokens.engine.coins.sim inst traces sims c a) :
    SimulatesTo (fun (c, a) => (client c, action a)) out f t
      fun (c, a) => Of.sylvanite_tokens.engine.coins.sim inst traces sims c a := fun (c, a) (d, b) r e ok => by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  have k := h (c, a) (d, a) r (congrArg (·, a) e₁) ok
  dsimp only at k ⊢
  rwa [← coins_action d e₂]
theorem coins : SimulatesTo (X := engine.Client Key State × machine.Action)
  (fun (c, a) => (client c, action a))
  (id)
  (fun (c, a) => engine.coins inst c a)
  (fun (c, a) => Of.sylvanite_tokens.engine.coins.tr inst traces c a)
  (fun (c, a) => Of.sylvanite_tokens.engine.coins.sim inst traces sims c a) := of_action coins_arm
end Sylvanite.Leak.Plain.Tokens
