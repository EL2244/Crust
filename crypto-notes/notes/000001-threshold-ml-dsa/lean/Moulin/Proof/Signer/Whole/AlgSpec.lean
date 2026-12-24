import Moulin.Proof.Signer.Whole.LawSpec
open Common
noncomputable section
namespace Moulin.Proof.Up
open Classical Finset Function Shared.Games Common
open Shared.Gauss (Chal times conj)
open scoped ENNReal

def Pairs : Prop := ∀ (a b : ℤ) (x s : Pair), slots a b (modP x) (modP s) = ntt fun k => (paired a b x s k : Fp)
def Reduces : Prop := ∀ (A : Mat) (s : Pair) qm, InRange s → (∀ c, (opened A s qm c).val < 2 ^ 20 * q) →
  reduced (opened A s qm) = Common.image A s
end Moulin.Proof.Up
