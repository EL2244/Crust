import Common.Dist
import Graupel.Proof.WeightsSpec
import Shared.Gauss.Lemmas.GadgetFreshGraupel
open Common
noncomputable section
namespace Graupel.Proof.Keep.Noise
open Graupel.Reshare.Range (chance)
open scoped ENNReal

def law : PMF Coefficients := each 15360 fun _ => gauss 4.53
end Graupel.Proof.Keep.Noise
