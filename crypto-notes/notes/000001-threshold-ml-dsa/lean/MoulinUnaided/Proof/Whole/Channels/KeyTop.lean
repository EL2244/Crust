import Common.Hops.Proof.LawVal
import MoulinUnaided.Proof.Whole.Channels.KeyBridge
import MoulinUnaided.Proof.Whole.Channels.VaultLazyBase
open _root_.Common Common.Coin Common.Hop Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise
open Classical Finset Function
open scoped ENNReal
open _root_.Common (ofCoins Tab lazyT avg laws beside)
open Common.Hop (val)
open _root_.Common (Game)
open Shared.Gauss.Tool.Hyb (tab val_ret val_pure val_draw val_ask val_bind val_map val_sample val_aside avg_bind' avg_map odds_val)
variable {G : Setup} {T : Kinds} {α β γ ω Q Z : Type} {R : Q → Type} {V : Z → Type}
  (f : Prf G T)

theorem avg_pair [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ] (g : β × γ → ℝ≥0∞) :
    avg (Common.unif (β × γ)) g = mean (Common.unif β) fun b => mean (Common.unif γ) fun c => g (b, c) := Moulin.Base.mean_flat_prod g
theorem lawM_unif_bind [Fintype β] [Nonempty β] (k : β → M Bool) :
    distM 0 (Coin.unif β >>= k) true = mean (Common.unif β) fun a => distM 0 (k a) true := by
  rw [lawM_bind, PMF.bind_apply, lawM_unif]; rfl
theorem box_eq (ν : (z : Z) → PMF (V z)) (host : (x : Q) → Unit → Common.Prog Z V (R x × Unit))
    (h : (x : Q) → Tab V → M (R x × Tab V)) (e : ∀ x F, (lazyT ν (host x ()) F).map (fun r => (r.1.1, r.2)) = distM 0 (h x F))
    (D : Caller R) : (Hop.box ν () host fun _ => True).chance D =
      (Hop.val (fun x F => distM 0 (h x F)) (fun b _ => indB b) (D ()) fun _ => none).toReal := by
  rw [Hop.box, chance_on]
  refine congrArg _ ((lazy_run ν host (fun b _ => pure (b && @decide True (Classical.propDecidable _))) (D ()) () _).trans ?_)
  generalize (fun _ => none : Tab V) = F
  induction D () generalizing F with
  | ret b => rw [Shared.Gauss.Tool.Hyb.val_ret, Shared.Gauss.Tool.Hyb.val_ret]; cases b <;> simp [lazy_pure, indB]
  | draw p k ih => rw [Shared.Gauss.Tool.Hyb.val_draw, Shared.Gauss.Tool.Hyb.val_draw]; exact congrArg _ (funext fun b => ih b F)
  | ask x k ih => rw [Shared.Gauss.Tool.Hyb.val_ask, Shared.Gauss.Tool.Hyb.val_ask, ← e, Shared.Gauss.Tool.Hyb.avg_map, Shared.Gauss.Tool.Hyb.avg_map]; exact congrArg _ (funext fun r => ih _ _)
theorem lazyT_call {X : Type} {V : X → Type} [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)] (x : X) (F : Tab V) :
    lazyT (fun x => Common.unif (V x)) (Common.call x) F = distM 0 (lazily x F) := by
  rw [← tab_lazily]
  unfold tab
  cases h : F x with
  | some v => exact lazyT_ask_some _ h
  | none => exact lazyT_ask_none _ h
theorem prf_eq {X ι : Type} {V : X → Type} [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)] (f : Block → (x : X) → V x)
    {D : Caller fun y : ι × X => V y.2} {D' : Over (fun y : ι × X => V y.2) Bool}
    (e : ∀ (ω : Type) (h : (y : ι × X) → ω → M (V y.2 × ω)) s,
      Hop.val (fun x s => distM 0 (h x s)) (fun b _ => indB b) (D ()) s = distM 0 (D'.under Coin.call h s) true) : prf f D = prfM 0 f D' := by
  unfold prf prfM PrM keying
  rw [← e, ← e, box_eq, box_eq]
  · exact fun x F => by rw [lazyT_map, PMF.map_comp, lazyT_call]; exact PMF.map_id _
  · exact fun x F => by rw [lazyT_map, PMF.map_comp, lawM_map]; exact congrArg _ (lazyT_call (V := fun _ => Block) x.1 F)
end MoulinUnaided.Whole.Pairwise
