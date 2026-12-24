import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinUnaided.Layout.Placing
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Whole.Commit.Scheme
import MoulinUnaided.Whole.Pairwise.Prf
open Common.Coin MoulinUnaided.Layout
noncomputable section
namespace Moulin.Proof.Called
open Classical Shared.Games Common MoulinUnaided.Box
open Moulin.Engine
open Moulin.Proof.Box (X)
attribute [local irreducible] crs trapdoor MoulinUnaided.Whole.LatticeCommit.comKeys layoutOf placing

theorem leaves_carry {Z Z' β γ : Type} {V : Z → Type} {V' : Z' → Type} {p : Common.Prog Z V β} {p' : Common.Prog Z' V' β}
    (h : ∀ P, Leaves P p → Leaves P p') (g : β → γ) {P : γ → Prop} (u : Leaves P (p.bind fun b => .ret (g b))) :
    Leaves P (p'.bind fun b => .ret (g b)) := by
  refine Hop.leaves_bind (P := fun b => P (g b)) (h _ ?_) fun _ e => e
  clear h
  induction p with
  | ret b => exact u
  | draw q f ih => exact fun b => ih b (u b)
  | ask x f ih => exact fun b => ih b (u b)
theorem serve_carry {Z Z' Q σ γ : Type} {V : Z → Type} {V' : Z' → Type} {R : Q → Type} {h : (x : Q) → σ → Common.Prog Z V (R x × σ)}
    {h' : (x : Q) → σ → Common.Prog Z' V' (R x × σ)} {c : Q} (g : R c → γ) {z} (hc : ∀ P, Leaves P (h c z) → Leaves P (h' c z)) {P}
    (u : Leaves P ((ofCoins (g <$> Coin.call c : Coin.Prog Q R γ)).serve h z)) :
    Leaves P ((ofCoins (g <$> Coin.call c : Coin.Prog Q R γ)).serve h' z) := leaves_carry hc (fun r => (g r.1, r.2)) u

end Moulin.Proof.Called
