import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawSim
import Common.Regularity.Proof.Ring
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
import Moulin.Proof.Circuit.Base1
import Moulin.Proof.Layer.Prim.Law
open Common Common.Hop
noncomputable section
namespace Moulin.Engine.Maj.Dig.Lines
open Classical Finset
open scoped ENNReal
open Common (ofCoins Two Tab lazyT avg)
open Common (Game Layer Nothing onBelow)
variable {It Pad Share Long P σ₀ Q α β κ : Type} {R : Q → Type} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long]

open Common.Hop (val)
open Shared.Gauss.Tool

section
variable {Q' σ τ υ I : Type} {R' : Q' → Type}
theorem val_sim {g : (y : Q') → τ → PMF (R' y × τ)} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → υ → PMF (R x × υ)}
    (Rel : σ → τ → υ → Prop) (step : ∀ x s t u F F', Rel s t u → (∀ r s' t' u', Rel s' t' u' → F' (r, u') ≤ F (r, s') t') →
      avg (h' x u) F' ≤ Hop.val g F (h x s) t) (p : Prog Q R β) {F : β × σ → τ → ℝ≥0∞} {F' : β → υ → ℝ≥0∞}
    (fin : ∀ r s' t' u', Rel s' t' u' → F' r u' ≤ F (r, s') t') : ∀ s t u, Rel s t u → Hop.val h' F' p u ≤ Hop.val g F (p.serve h s) t := by
  induction p with
  | ret a => intro s t u e; rw [val_ret]; exact (fin a s t u e).trans (Eq.ge (val_ret ..))
  | draw q k ih => intro s t u e; rw [val_draw]; exact (Hyb.avg_mono _ fun b => ih b s t u e).trans (val_draw ..).ge
  | ask x k ih =>
    intro s t u e
    rw [val_ask]
    exact (step x s t u _ _ e fun r s' t' u' e' => ih r s' t' u' e').trans (Hyb.val_bind ..).ge
theorem val_up (g : (y : Q) → τ → PMF (R y × τ)) (p : Prog Q R β) (F : β → τ × Tab Nothing → ℝ≥0∞) (z e) :
    Hop.val (Hyb.both g fun e : Empty => e.elim) F (p.via fun y => call (Sum.inl y)) (z, e) = Hop.val g (fun a z => F a (z, e)) p z := by
  induction p generalizing z with
  | ret b => exact (val_ret ..).trans (val_ret g (fun a z => F a (z, e)) b z).symm
  | draw q k ih => exact (val_draw ..).trans ((congrArg _ (funext fun i => ih i z)).trans (val_draw ..).symm)
  | ask x k ih =>
    rw [val_ask]
    exact (val_ask ..).trans ((Hyb.avg_map ..).trans (congrArg _ (funext fun r => ih _ _)))
end

end Moulin.Engine.Maj.Dig.Lines
