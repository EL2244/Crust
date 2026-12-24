import MoulinMajority.Witness.Controls.RunShowBlindPass
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem settle_pre (T : Table G3) (δ : Party G3 → ℕ → Pair) (W : World G3) (c : ℕ) (a : PrepRun G3)
    (f : PreCommit G3 (PrepResult G3)) (F : (Response G3 × World G3) × (U1 G3).σ → ℝ≥0∞) (hF : ContOk F)
    (hP : ∀ (b : PrepRun G3) (tg : List (Tag G3)), b.transcript = a.transcript → PreW { W with runs := W.runs.set c b, tags := tg })
    (hta : a.transcript.task.Ok) (hI : ∀ I, a.transcript.sid = some I → I ∈ W.tables.map (·.1)) :
    avg ((W.settle (redrawnMode T δ) c a f) s1) F ≤ (Fintype.card Moulin.Fp : ℝ≥0∞)⁻¹ := by
  cases f with
  | send s k =>
    rw [settle_fly]
    erw [avg_pmf_pure]
    exact hF.none_ok _ _ (hP _ _ rfl)
  | fail =>
    rw [settle_fail]
    erw [avg_pmf_pure]
    exact hF.none_ok _ _ (hP a W.tags rfl)
  | done κ =>
    rw [settle_done]
    exact pass_pre T δ _ _ κ F hF (hP _ W.tags rfl) hta hI
  | ask x k => exact x.elim
end MoulinMajority.Ablation.Game
