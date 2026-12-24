import Refine.PingoHelped.Statement
import Refine.PingoHelped.Proof.Low
import Refine.PingoHelped.Proof.Low.Engine
import Refine.PingoHelped.Proof.Low.Shape
import Refine.PingoHelped.Proof.Low.Nonce
import Refine.PingoHelped.Proof.Draws
import Refine.PingoHelped.Proof.Steps
import Refine.PingoHelped.Proof.Rules
import Refine.PingoHelped.Proof.Desk.Pools
import Refine.PingoHelped.Proof.Desk.Blocks
import Refine.PingoHelped.Proof.Desk.Combine
import Refine.PingoHelped.Proof.Desk.Picks
import Refine.PingoHelped.Proof.Desk.Mu
import Refine.Pingo.Proof.Engine.Model
/-! # The tops of the tie of glaze-helped -/
namespace Refine.PingoHelped
theorem parts : Numbers ∧ Scoring ∧ Proving := ⟨numbers, scoring, proving⟩
theorem engine : Engines ∧ Rigs ∧ OwnEngine ∧ Pingo.AsModel ∧ Nonempty Pingo.Tower ∧ Guards :=
  ⟨Eng.engines, Eng.rigs, Eng.ownEngine, Pingo.Eng.asModel, Pingo.Eng.towers.1, Eng.guards⟩
theorem keyCheck : KeyCheck := ⟨shapes, roomy⟩
theorem draws : Nonces := nonces
theorem session : Refines := refines
theorem ownCalls : OwnRest ∧ Joined ∧ OwnCalls := ⟨ownRest, joined_draws, own_calls Eng.ownEngine⟩
theorem rules : Once ∧ Roles := ⟨once, roles⟩
theorem desk : Pools ∧ Blocks ∧ KeepsCoins ∧ KeepsMu ∧ OwnPicks := ⟨pools, blocks, keepsCoins, keepsMu, ownPicks⟩
theorem combining : Combines := combines
end Refine.PingoHelped
