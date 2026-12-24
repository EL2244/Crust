import Shared.Gauss.Text
import Moulin.Proof.Gauss.Numbers.Bridge
open Common
noncomputable section
namespace Shared.Gauss.Numbers
open Classical Finset Real
open scoped ENNReal
open Shared.F3.Ring (Ix Vq Abar blk)
open Shared.Mldsa.Rime (wP nsq rho)

theorem image_scale (A : Mat) (c : Chal) (s : Pair) :
    Common.image A (scale c s.1, scale c s.2) = scale c (Common.image A s) := by
  simp only [Common.image, modq_scale, app_scale, scale_add]

end Shared.Gauss.Numbers
