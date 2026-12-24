import MoulinMajority.Witness.Controls.RunFitSplit
open Shared.Gauss
noncomputable section
namespace MoulinMajority.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem val_zero_supp {Q σ α : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (fin : α → σ → ℝ≥0∞) :
    ∀ (A : Prog Q R α) (s : σ), (∀ r ∈ (lawWith h A s).support, fin r.1 r.2 = 0) → Hop.val h fin A s = 0 := by
  intro A
  induction A with
  | ret a => intro s hf; rw [Tool.Hyb.val_ret]; exact hf (a, s) (by simp [lawWith])
  | draw p k ih =>
    intro s hf
    rw [Tool.Hyb.val_draw]
    refine le_antisymm ((Find.avg_mono_supp p (g := fun _ => 0) fun b hb => (ih b s fun r hr => hf r ?_).le).trans
      (Tool.Hyb.avg_const p 0).le) bot_le
    simp only [lawWith, PMF.mem_support_bind_iff]
    exact ⟨b, hb, hr⟩
  | ask x k ih =>
    intro s hf
    rw [Tool.Hyb.val_ask]
    refine le_antisymm ((Find.avg_mono_supp _ (g := fun _ => 0) fun r hr => (ih r.1 r.2 fun r' hr' => hf r' ?_).le).trans
      (Tool.Hyb.avg_const _ 0).le) bot_le
    simp only [lawWith, PMF.mem_support_bind_iff]
    exact ⟨r, hr, hr'⟩

def EndsLost : Prop := ∀ T, ¬ BadT T →
  ∀ r ∈ (lawWith (stepC noFit true ρ0 (μS.fixT 0 T)) A3 ((World.empty, false) : World G3 × (U3 G3).σ)).support,
    r.2.2 = true

theorem losesAt_of (h : EndsLost) : LosesAt := fun T hT => by
  unfold worthC
  refine val_zero_supp _ _ A3 _ fun r hr => ?_
  simp only [pay3, h T hT r hr]
  exact if_neg (fun e => Bool.noConfusion e)
end MoulinMajority.Ablation.Game.Fit
