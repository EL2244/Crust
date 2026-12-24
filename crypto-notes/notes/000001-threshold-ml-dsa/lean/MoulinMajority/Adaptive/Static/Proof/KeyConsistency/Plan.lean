-- Counterpart under static corruption: `MoulinMajority.Proof.KeyConsistency.Plan`.
import Moulin.Proof.Signer.Whole.Base
import Moulin.Proof.Signer.Whole.KeyPlan
import MoulinMajority.Adaptive.Static.Model.Steps
open Common Moulin Moulin.Proof
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup}

def KeyAbove : Prop := ∀ (G : Setup) (g : Oracles) (A : Adversary G Unit), G.Ok → (G.maxKeys = 0 ∨ Up.Good g) →
  upper g inconsistent A ≤ G.maxRuns / 2 ^ 690 + G.maxKeys * (3 / 2 ^ 148)

def movedOf (s1 : Vec 5 ℤ) (mb : Fin 21 → Fp) (mq : Vec 5 Fq) (mbq : Fin 21 → Fq) : Vals := fun k =>
  (if k < 1280 then ((nth s1 k : ℤ) : Fp) else nth mb (k - 1280), if k < 1280 then nth mq k else nth mbq (k - 1280))

def tzOf (c : Proof.Class) (A : Mat) (s : Pair) (qm : Proof.Quotient) : Vals :=
  publicVectorShares A fun | .key => cut (2944, 0) (keyAndGram c.row s) | .quotient => ofP (nth fun k => ((qm k).val : Fp)) | _ => 0
def KeyTest : Prop := ∀ (c : Proof.Class) (A : Mat) (s : Pair) (qm : Proof.Quotient), s ∈ keyLaw.support → InRange s ∧
  ((∀ k < 1536, ((tzOf c A s qm k).1).val < 2 ^ 20 * q) → Common.image A s = reduced fun k => (tzOf c A s qm k).1) ∧
  (bits c.row s = (true, true) → Passes c.row s)
end MoulinMajority.Adaptive
