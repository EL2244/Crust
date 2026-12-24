import Graupel.Resets.Proof.MirrorBatch
import Graupel.Resets.Proof.MirrorCells
import Graupel.Resets.Proof.MirrorLow
import Graupel.Resets.Proof.MirrorSign
import Graupel.Resets.Proof.MirrorSound
import Graupel.Resets.Proof.MirrorTop
/-! # Graupel under copies: from the game on random functions to single attempts -/
namespace Graupel.Resets
open Mirror

theorem mirrors : Mirrors := Mirror.lifted (simulated_of stays (keeps one_order) batch_steps sign_steps ends)
end Graupel.Resets
