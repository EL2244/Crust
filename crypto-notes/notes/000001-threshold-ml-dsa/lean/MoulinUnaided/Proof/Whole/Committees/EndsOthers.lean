import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawSim
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
import Moulin.Proof.Layer.Prim.Law
import MoulinUnaided.Whole.Pairwise.Prf
open Common Common.Hop
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Lines.Ends
open Classical Finset MoulinUnaided.Whole.Pairwise
open scoped ENNReal
open Common (ofCoins Two Tab lazyT avg)
open Common (Game Layer Nothing onBelow)
variable {It Pad Share Long P σ₀ Q α β κ : Type} {R : Q → Type} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long]

open Common.Hop (val)
open Shared.Gauss.Tool

section
variable {Q' σ τ υ : Type} {R' : Q' → Type}
theorem val_dead {h' : (x : Q) → υ → PMF (R x × υ)} {Dead : υ → Prop} {c : υ → ℝ≥0∞}
    (stay : ∀ x u, Dead u → (∀ r ∈ (h' x u).support, Dead r.2) ∧ avg (h' x u) (c ·.2) = c u)
    (p : Prog Q R β) {F' : β → υ → ℝ≥0∞} (flat : ∀ r u, Dead u → F' r u = c u) : ∀ u, Dead u → Hop.val h' F' p u = c u := by
  induction p with
  | ret a => intro u e; rw [val_ret]; exact flat a u e
  | draw q k ih => intro u e; rw [val_draw]; exact (congrArg _ (funext fun b => ih b u e)).trans (avg_const _ _)
  | ask x k ih =>
    intro u e
    have h (r) (hr : r ∈ (h' x u).support) := ih r.1 r.2 ((stay x u e).1 r hr)
    rw [val_ask, ← (stay x u e).2]
    exact le_antisymm (avg_le_avg fun r hr => (h r hr).le) (avg_le_avg fun r hr => (h r hr).ge)
theorem val_until {g : (y : Q') → τ → PMF (R' y × τ)} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → υ → PMF (R x × υ)}
    (Rel : σ → τ → υ → Prop) {Dead : υ → Prop} {c : υ → ℝ≥0∞}
    (stay : ∀ x u, Dead u → (∀ r ∈ (h' x u).support, Dead r.2) ∧ avg (h' x u) (c ·.2) = c u)
    (step : ∀ x s t u F F', Rel s t u → (∀ r s' t' u', Rel s' t' u' → F' (r, u') ≤ F (r, s') t') →
      (∀ r r' u', Dead u' → F' (r, u') = F' (r', u')) → avg (h' x u) F' ≤ Hop.val g F (h x s) t)
    (p : Prog Q R β) {F : β × σ → τ → ℝ≥0∞} {F' : β → υ → ℝ≥0∞}
    (fin : ∀ r s' t' u', Rel s' t' u' → F' r u' ≤ F (r, s') t') (flat : ∀ r u, Dead u → F' r u = c u) :
    ∀ s t u, Rel s t u → Hop.val h' F' p u ≤ Hop.val g F (p.serve h s) t := by
  induction p with
  | ret a => intro s t u e; rw [val_ret]; exact (fin a s t u e).trans (Eq.ge (val_ret ..))
  | draw q k ih => intro s t u e; rw [val_draw]; exact (Hyb.avg_mono _ fun b => ih b s t u e).trans (val_draw ..).ge
  | ask x k ih =>
    intro s t u e
    rw [val_ask]
    exact (step x s t u _ _ e (fun r s' t' u' e' => ih r s' t' u' e') fun r r' u' e' =>
      (val_dead stay (k r) flat u' e').trans (val_dead stay (k r') flat u' e').symm).trans (Hyb.val_bind ..).ge
end

end MoulinUnaided.Whole.DigestLayer.Lines.Ends
