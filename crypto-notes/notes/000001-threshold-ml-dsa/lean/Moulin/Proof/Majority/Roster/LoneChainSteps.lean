import Moulin.Proof.Engine.Inner
import Moulin.Proof.Majority.Roster.LoneChainBase
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.KeyStore.Chain
open Classical
open Finset hiding val
open scoped ENNReal
open _root_.Common (Near avg)
def Keying : Prop := ∀ (G : Setup) D n, ∀ k ∈ (distM 0 (upTo (G := G) D n (LatticeCommit.comKeys 0))).support, Keyed n k
end MoulinUnaided.Whole.KeyStore.Chain
