import Graupel.Proof.HeadCloseOne
import Graupel.Proof.HeadCloseTwo
import Graupel.Proof.HeadCoverMain
import Graupel.Proof.HeadCoverSmooth
import Graupel.Proof.HeadCoverTails
import Graupel.Proof.HeadFourNear
import Graupel.Proof.HeadFourParts
import Graupel.Proof.HeadLabelLow
import Graupel.Proof.HeadLabelMain
import Graupel.Proof.HeadPolyCurve
import Graupel.Proof.HeadThetaModel
import Graupel.Proof.HeadWinMain
import Graupel.Proof.HeadWinRun
namespace Graupel.Proof.Head
open Mldsa.LawG.VG

theorem close : Close := ⟨Count.One.close, Count.Two.close⟩
theorem coin : Coin := coin_of close
theorem near : Near := near_of parts split cover fall coin model_ok lowSum
theorem certified : Certified :=
  ⟨windows_of tails near (smooth_of tails curve) run_ok curve steady,
    labels_of meanSquare fall coin mask_ok (band_of parts split cover)⟩
end Graupel.Proof.Head
