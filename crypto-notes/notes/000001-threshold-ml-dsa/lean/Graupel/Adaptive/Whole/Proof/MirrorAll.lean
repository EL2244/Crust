import Graupel.Adaptive.Whole.Proof.MirrorBatch
import Graupel.Adaptive.Whole.Proof.MirrorCells
import Graupel.Adaptive.Whole.Proof.MirrorCount
import Graupel.Adaptive.Whole.Proof.MirrorLow
import Graupel.Adaptive.Whole.Proof.MirrorSign
import Graupel.Adaptive.Whole.Proof.MirrorTop
/-! # From the real game to single attempts -/
namespace Graupel.Falls
open Mirror

theorem mirrors : Mirrors := mirrors_of outer (simulated_of keeps reads fun E G s h m γ i run x₀ x z S _ =>
  (Classical.em (Signing ((h.state i).run run) x)).elim (sign_steps E G s h m γ i run x₀ x z S) (batch_steps E G s h m γ i run x₀ x z S))
  Mirror.lifted
end Graupel.Falls
