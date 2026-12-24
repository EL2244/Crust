-- Counterpart under static corruption: `MoulinHelped.Proof.KeyConsistency.Plan`.
import Moulin.Proof.Signer.Whole.Base
import Moulin.Proof.Signer.Whole.KeyPlan
import MoulinHelped.Adaptive.Static.Model.Steps
open Common Moulin Moulin.Proof MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup}

def tzOf (c : Proof.Class) (A : Mat) (s : Pair) (qm : Proof.Quotient) : Vals :=
  publicVectorShares A fun | .key => cut (2944, 0) (keyAndGram c.row s) | .quotient => ofP (nth fun k => ((qm k).val : Fp)) | _ => 0
def KeyTest : Prop := ∀ (c : Proof.Class) (A : Mat) (s : Pair) (qm : Proof.Quotient), s ∈ keyLaw.support → InRange s ∧
  ((∀ k < 1536, ((tzOf c A s qm k).1).val < 2 ^ 20 * q) → Common.image A s = reduced fun k => (tzOf c A s qm k).1) ∧
  (bits c.row s = (true, true) → Passes c.row s)
end MoulinHelped.Adaptive
