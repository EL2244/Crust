import Graupel.Proof.WeightsSpec
import Graupel.Reshare.Statement.Sharing
import Shared.Gauss.Lemmas.GadgetFreshGraupel
noncomputable section
namespace Graupel.Proof.Keep
open Classical Finset Function Polynomial
open Common hiding Drawn
open Common (Game Layer Gains Sends)
open Graupel.Reshare.Range (chance Under)
open Graupel (RQ)
open Graupel.Proof.Bind (Multiple Shares coefs)
open Graupel.Proof.Weights (Cell Holds Drawn decode eps mass closed)

def centre (x : RQ) : Coefficients := fun k => (coefs x k).valMinAbs

end Graupel.Proof.Keep
