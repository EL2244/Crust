import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Moulin.Proof.Chain.GateInst
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Model.Task
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Shared.Games Common Moulin.Proof
open Moulin.Proof.Box (Ora X)
open scoped ENNReal

def RhoMass : Prop := ∀ r : Shared.Gauss.Key, (unif Omega).toOuterMeasure {ω | rhoOf ω = r} ≤ .ofReal (1 / 2 ^ 251)

end MoulinMajority.AllKeys
