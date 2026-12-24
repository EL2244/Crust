import Flurry.Model.BridgeSetup
import Flurry.Statement.Samplers
/-! # The signatures and decapsulations that the reductions of the bridge ask for

This file holds one claim, OwnFull. It counts the signatures and decapsulations that the reductions to the identity keys and to the KEM ask for around liftFull.

The work between calls is not counted. The term for MLWE in SecureList and FiguresList names toKey, whose state is a distribution on real vectors, so its cost does not show. -/
noncomputable section
namespace Flurry.Model.Bridge
open Common Classical Finset

/-- **Signatures and decapsulations.** Over qS moves the forger against an identity key asks for at most N + qS signatures. The attacker on a KEM key asks for
at most N decapsulations. A refused Join of the full game decapsulates nothing and may be sent again, so only the one Join that passes counts. The timing of Decaps is outside. -/
def OwnFull (W : Scene) : Prop := ∀ (Λ : Lasting) w (𝒪 : Opponent W w) qS qD v, Orders 𝒪 qS qD v →
  let S := strings Λ W; let 𝒜 := liftFull Λ 𝒪
  (∀ p pk, Law.Calls Sum.isRight (Setup.toEuf S 𝒜 p pk) (W.L.n + qS)) ∧
  ∀ x ch, Law.Calls Sum.isRight (Setup.toKem S 𝒜 x ch) W.L.n
end Flurry.Model.Bridge
