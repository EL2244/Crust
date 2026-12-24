import Moulin.Proof.Layer.Prim.Law
noncomputable section
namespace Shared.Gauss.Tool.Hyb
open Classical Function Common
open scoped ENNReal
variable {Q α σ : Type} {R : Q → Type}
theorem val_zero {h : (x : Q) → σ → PMF (R x × σ)} {fin : α → σ → ℝ≥0∞} (Dead : σ → Prop) (last : ∀ a s, Dead s → fin a s = 0)
    (step : ∀ x s F, Dead s → (∀ r, Dead r.2 → F r = 0) → avg (h x s) F = 0) (p : Prog Q R α) {s : σ} (hs : Dead s) :
    Hop.val h fin p s = 0 := by
  induction p generalizing s with
  | ret a => simp [last a s hs]
  | draw p k ih => simp [ih _ hs, avg_const]
  | ask x k ih => exact (val_ask ..).trans (step x s _ hs fun r hr => ih _ hr)
end Shared.Gauss.Tool.Hyb
