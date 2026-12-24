import Moulin.Proof.Majority.Link.ComCoinDefer
import Moulin.Proof.Majority.Link.ComCoinWrap
import Moulin.Proof.Majority.Roster.LoneChainLaw
open Common Shared.Gauss Moulin.Engine.Maj.Com MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.KeyStore.Chain
open Classical Function
open Finset hiding val
open scoped ENNReal
open Common (avg ofCoins Two Tab lazyT lazyT_map)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (tab avg_map avg_bind' val_pure val_bind val_map val_sample val_aside)
variable {α β Z Z' : Type} {V : Z → Type} {V' : Z' → Type}

theorem lazyT_right (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (p : Prog Z' V' β) (T T')
    (g : β × Tab (Two V V') → ℝ≥0∞) :
    avg (lazyT (laws ν ν') (p.via (R' := Two V V') fun z => call (Sum.inr z)) (join T T')) g =
      avg (lazyT ν' p T') fun r => g (r.1, join T r.2) := by
  have law {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V β) (T) (g : β × Tab V → ℝ≥0∞) :
      avg (lazyT ν p T) g = val (tab ν) (fun b T => g (b, T)) p T := by
    induction p generalizing T with
    | ret a => exact pure_both rfl
    | draw p k ih => simp only [lazyT_draw, avg_bind', ih, Tool.Hyb.val_draw]
    | ask z k ih =>
      cases e : T z with
      | some v => simp [lazyT_ask_some k e, tab, e, avg_pure, ih]
      | none => simp [lazyT_ask_none k e, tab, e, avg_bind', avg_map, ih]
  rw [law, law]
  induction p generalizing T' with
  | ret a => exact pure_both rfl
  | draw p k ih =>
    exact (Tool.Hyb.val_draw ..).trans ((congrArg _ (funext fun b => ih b T')).trans (Tool.Hyb.val_draw ..).symm)
  | ask z k ih =>
    refine (Tool.Hyb.val_bind' ..).trans ((val_call (R := Two V V') _ (Sum.inr z) _ _).trans ((tab_right ..).trans ?_))
    exact (congrArg _ (funext fun r : V' z × Tab V' => ih r.1 r.2)).trans (Tool.Hyb.val_ask ..).symm
theorem late_fst (K : ComKey) (u : Value) : (late K u).map (·.1) = unif Moulin.Engine.Piece := by
  rw [late, PMF.map_bind]
  simp only [PMF.map_comp]
  exact (congrArg _ (funext fun x => PMF.map_const _ x)).trans (PMF.bind_pure _)

end MoulinUnaided.Whole.KeyStore.Chain
