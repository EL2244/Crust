import Moulin.Proof.Signer.Whole.Base
import Moulin.Proof.Signer.Whole.KeyPlan
import MoulinHelped.Model.Steps
open Common Moulin Moulin.Proof MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup}

def KeyAbove : Prop := ∀ (G : Setup) (g : Oracles) (A : Adversary G Unit), G.Ok → (G.maxKeys = 0 ∨ Up.Good g) →
  upper g inconsistent A ≤ G.maxRuns / 2 ^ 336 + G.maxKeys * (3 / 2 ^ 148)

def Test26 (w : Weights) (r M : Vals) : Prop := ∀ l : Fin 21,
  ((((rowsOn w M l).1 - (r (1280 + l)).1).valMinAbs - weigh w (fun k => (r k).1.valMinAbs) l : ℤ) : Fq) =
    (rowsOn w M l).2 + (rowsOn w r l).2
def movedOf (s1 : Vec 5 ℤ) (mb : Fin 21 → Fp) (mq : Vec 5 Fq) (mbq : Fin 21 → Fq) : Vals := fun k =>
  (if k < 1280 then ((nth s1 k : ℤ) : Fp) else nth mb (k - 1280), if k < 1280 then nth mq k else nth mbq (k - 1280))
def KeyRare : Prop := ∀ (g : Oracles) (rid : Dig) (s1 : Vec 5 ℤ) (mb : Fin 21 → Fp) (mq : Vec 5 Fq) (mbq : Fin 21 → Fq)
  (r : Vals), Up.Good g → size s1 ≤ 15 → (∃ k, mq k + ((r k).1.valMinAbs : Fq) + (r k).2 ≠ (s1 k : Fq)) →
  avg (unif Omega) (fun ω => if Test26 (g (.tie rid ω)) r (movedOf s1 mb mq mbq) then 1 else 0) ≤ 3 / 2 ^ 148

def tzOf (c : Proof.Class) (A : Mat) (s : Pair) (qm : Proof.Quotient) : Vals :=
  publicVectorShares A fun | .key => cut (2944, 0) (keyAndGram c.row s) | .quotient => ofP (nth fun k => ((qm k).val : Fp)) | _ => 0
def KeyTest : Prop := ∀ (c : Proof.Class) (A : Mat) (s : Pair) (qm : Proof.Quotient), s ∈ keyLaw.support → InRange s ∧
  ((∀ k < 1536, ((tzOf c A s qm k).1).val < 2 ^ 20 * q) → Common.image A s = reduced fun k => (tzOf c A s qm k).1) ∧
  (bits c.row s = (true, true) → Passes c.row s)
end MoulinHelped
