import Common.Hops.Statement.ExpandA
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinUnaided.Layout.Placing
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Whole.Commit.Scheme
import MoulinUnaided.Whole.Pairwise.Prf
open Common.ExpandA Common.Hop MoulinUnaided.Layout
noncomputable section
namespace Moulin.Proof.Late.Wide
open Classical Shared.Games Common MoulinUnaided.Box
open Moulin.Engine
open _root_.Common (Layer Gains Nothing Sends onBelow)
open Common.Hop (lower)
open Moulin.Proof.Chain (toOne toCore toKey toSis)
open Moulin.Proof.Box (X)
attribute [local irreducible] crs trapdoor MoulinUnaided.Whole.LatticeCommit.comKeys layoutOf placing

theorem fits_of {Y U : Type} (g : Nonempty (Y ↪ U)) : (decide (IsEmpty (Y ↪ U))).toNat ≤ 0 :=
  Nat.le_of_eq (congrArg Bool.toNat (decide_eq_false (not_isEmpty_iff.2 g)))
theorem none_expand {Z : Type} {V : Z → Type} {d : Z → Bool} {read : ExpandA.Spot → Prog Z V ExpandA.Stream}
    (h : ∀ q, Law.Calls d (read q) 0) (rho) (n) : Law.Calls d (expandA read rho) n :=
  Law.calls_mono (calls_each (n := 0) fun _ => calls_each (n := 0) fun _ => Law.calls_map.2 (h _)) (Nat.zero_le _)

end Moulin.Proof.Late.Wide
