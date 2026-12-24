import Graupel.Moves.Proof.MirrorBatch
import Graupel.Moves.Proof.MirrorLift
import Graupel.Moves.Proof.MirrorLow
import Graupel.Moves.Proof.MirrorRounds
import Graupel.Moves.Proof.MirrorSign
import Graupel.Moves.Proof.MirrorTop
import Graupel.Moves.Proof.MirrorVaultWalk
import Graupel.Moves.Proof.SoundGuard
/-! # Across resharing: the layer front simulates the players over the hidden stores -/
namespace Graupel.Reshare.Moves.Mirror
theorem tools : Tools :=
  ⟨keeps, reads, stays, asks keeps reads stays, coined keeps reads stays, padded keeps reads stays, gated keeps reads stays, walks⟩
theorem mirrors : Mirrors := lifted (topped tools Sound.guarded (thinned_of sign_steps batch_steps) leaned plained)
end Graupel.Reshare.Moves.Mirror
