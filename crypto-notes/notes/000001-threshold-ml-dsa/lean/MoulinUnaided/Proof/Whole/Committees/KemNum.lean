import Common.Hops.Statement.ShortStream
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.Inner
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Whole.Kit
open Common.ExpandA
noncomputable section
namespace MoulinUnaided.Whole.Setting
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join Finset _root_.Real
open Moulin.Engine
open MoulinUnaided.Whole.KeyStore (Store)
open MoulinUnaided.Whole.CrsLayer (naming)
open Common.Gains (quantum)
open _root_.Common (Gains)
open Moulin.Proof.Chain (toKey toSis)
open Moulin.Proof.Box (X)
set_option exponentiation.threshold 6000
variable {n d h M j : ℕ} {G : Box.Setup} {k : Kit G}

theorem own_le (hu : k.N.count + Fintype.card (Pairwise.OnHosts.Slot k.N) ≤ 2 ^ 64) (hc : k.c ≤ 26) (hM : M ≤ 2 ^ 76) :
    own k M ≤ 2 ^ 90 :=
  (Nat.add_le_add (Nat.mul_le_mul hc hu) (Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left 510 hc) 1024)
    (Nat.add_le_add_right hM 4))).trans (by norm_num)
theorem hidden_front (v : Gains) (j x) : plusShort (front v M k) j x = plusShort v (j + own k M) x := by
  simp only [plusShort, front, Gains.under, id, one_mul]
end MoulinUnaided.Whole.Setting
