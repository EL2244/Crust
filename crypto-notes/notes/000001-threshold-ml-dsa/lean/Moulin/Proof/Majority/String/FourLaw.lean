import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Engine.Inner
import Moulin.Proof.Majority.Keep.Digest
import MoulinUnaided.Whole.Commit.Store
open Common.Hop Moulin.Engine.Maj
noncomputable section
namespace MoulinUnaided.Whole.KeyStore.Fourth
open Classical
open Finset hiding val
open scoped ENNReal
open _root_.Common (avg ofCoins Two Tab)
open Common.Hop (val)
open _root_.Common (odds)

attribute [local irreducible] answer paired layer
theorem ind_decide (E : Prop) : indB (decide E) = if E then 1 else 0 := by by_cases h : E <;> simp [h, indB]
end MoulinUnaided.Whole.KeyStore.Fourth
