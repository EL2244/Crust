import Block.Statement.Reduction
import MoulinUnaided.Statement.Counts
/-! # The simulator is cheap

It passes each call of an oracle on as one call, and answers each other call with few calls of its own. `Light` is that of
`MoulinUnaided.Statement.Counts`. Running time is not counted. -/
noncomputable section
namespace Block
open Common Common.Hop
open MoulinUnaided (Light)
open MoulinTracked.Signer (Kit)

/-- **The simulator of the core** makes at most 35 calls of the oracles and 4 other calls to the ideal signer for a message. -/
def Core.Cheap : Prop := ∀ [Kit] Q, Light Core.Call.isOracle MoulinTracked.Signer.Call.isOracle (Core.simulate Q) 35 4
/-- The host that the step from the scheme to the core puts around the adversary. -/
def coreHost [Kit] (Q : Caps) (x : Threshold.Move (scheme Q)) (g : Threshold.Config (shadow Q)) :
    Cored (x.Reply × Threshold.Config (shadow Q)) := (toShadow Q x).serve (capped (shadow Q) Q).answer g
/-- **The step to the core** makes at most 42 calls of the oracles and 12 other calls for a move. -/
def CheapToCore : Prop := ∀ [Kit] Q, Light Threshold.Move.isOracle Core.Call.isOracle (coreHost Q) 42 12
/-- **The whole reduction** makes `n + 462 M` calls of the oracles and `48 M` other calls around an adversary with `n` and `M`. -/
def Counted : Prop := ∀ [Kit] Q C (A : Threshold.Adversary (scheme Q) (Threshold.Forgery τ)) n M,
  (∀ i, Law.Calls Threshold.Move.isOracle (A i) n) → Sends Threshold.Move.isOracle A M →
  let B := Core.simulator Q (toCore Q C A)
  (∀ i, Law.Calls MoulinTracked.Signer.Call.isOracle (B i) (n + 462 * M)) ∧ Sends MoulinTracked.Signer.Call.isOracle B (48 * M)
end Block
