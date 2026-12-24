import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
import MoulinUnaided.Proof.Whole.Channels.KeyTop
open _root_.Common Common.Coin Common.Hop Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise
open Classical Finset Function
open scoped ENNReal
open _root_.Common (ofCoins Tab lazyT avg laws beside)
open Common.Hop (val)
open _root_.Common (Game)
open Shared.Gauss.Tool.Hyb (tab val_ret val_pure val_draw val_ask val_bind val_map val_sample val_aside avg_bind' avg_map odds_val)
variable {G : Setup} {T : Kinds} {α β γ ω Q Z : Type} {V : Z → Type}
  (f : Prf G T)

theorem prf_sides {X ι : Type} {V : X → Type} [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)] (f : Block → (x : X) → V x)
    {D : Caller fun y : ι × X => V y.2} {D' : Over (fun y : ι × X => V y.2) Bool}
    (e : ∀ (ω : Type) (h : (y : ι × X) → ω → M (V y.2 × ω)) s,
      Hop.val (fun x s => distM 0 (h x s)) (fun b _ => indB b) (D ()) s = distM 0 (D'.under Coin.call h s) true) :
    (keying ι f true).chance D = PrM 0 (D'.under Coin.call (fun y T => (fun r => (f r.1 y.2, r.2)) <$> lazily (V := fun _ => Block) y.1 T)
      fun _ => none) ∧ (keying ι f false).chance D = PrM 0 (D'.under Coin.call lazily fun _ => none) := by
  unfold PrM keying
  rw [← e, ← e, box_eq, box_eq]
  · exact ⟨rfl, rfl⟩
  · exact fun x F => by rw [lazyT_map, PMF.map_comp, lazyT_call]; exact PMF.map_id _
  · exact fun x F => by rw [lazyT_map, PMF.map_comp, lawM_map]; exact congrArg _ (lazyT_call (V := fun _ => Block) x.1 F)
end MoulinUnaided.Whole.Pairwise
