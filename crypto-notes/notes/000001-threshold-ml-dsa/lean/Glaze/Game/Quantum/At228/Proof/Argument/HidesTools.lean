import JointTest.Proof.Store
import Common.OracleGames.Proof.Mean
import Common.OracleGames.Proof.Relabel
import Common.Ladder.Proof.Convolve
import Glaze.Game.Proof.Argument.HidesTools
/-! # Hidden values beside a run -/
noncomputable section
namespace Glaze.Game.At228.Argument
open Common Function Classical JointTest.Store
open scoped ENNReal
variable {Q Z I X α β γ σ τ : Type} {R : Q → Type} {V : Z → Type}

/-- What a step may use of the values that the rest of a run gives. -/
structure Rest (Rel : τ → PMF X → Prop) (abs : τ → X → σ) (Won : τ → Prop) (Lost : σ → Prop) (F₁ : α × σ → ℝ≥0∞) (F₂ : α × τ → ℝ≥0∞) : Prop where
  le_one : ∀ r, F₁ r ≤ 1
  won : ∀ r, Won r.2 → 1 ≤ F₂ r
  lost : ∀ r, Lost r.2 → F₁ r = 0
  rel : ∀ a s μ, Rel s μ → mean μ (fun x => F₁ (a, abs s x)) ≤ F₂ (a, s)
/-- The first host holds hidden values, whose distribution the state of the second host describes. -/
theorem hidden_run {h₁ : (x : Q) → σ → PMF (R x × σ)} {h₂ : (x : Q) → τ → PMF (R x × τ)} {Rel : τ → PMF X → Prop} {abs : τ → X → σ}
    {Won : τ → Prop} {Lost : σ → Prop} (won : ∀ x s, Won s → ∀ r ∈ (h₂ x s).support, Won r.2)
    (lost : ∀ x s, Lost s → ∀ r ∈ (h₁ x s).support, Lost r.2)
    (step : ∀ x s μ F₁ F₂, Rel s μ → Rest Rel abs Won Lost F₁ F₂ → mean μ (fun t => mean (h₁ x (abs s t)) F₁) ≤ mean (h₂ x s) F₂)
    {φ₁ : α × σ → ℝ≥0∞} {φ₂ : α × τ → ℝ≥0∞} (last : Rest Rel abs Won Lost φ₁ φ₂) (p : Prog Q R α) {s μ} (hs : Rel s μ) :
    mean μ (fun t => mean (lawWith h₁ p (abs s t)) φ₁) ≤ mean (lawWith h₂ p s) φ₂ := by
  induction p generalizing s μ with
  | ret a => simpa only [lawWith, mean_pure] using last.rel a s μ hs
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm]
    exact mean_mono _ fun b _ => ih b hs
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    exact step x s μ _ _ hs ⟨fun r => mean_le_one _ last.le_one,
      fun r hr => le_mean _ fun y hy => last.won y (lawWith_inv won _ hr y hy),
      fun r hr => (mean_congr _ fun y hy => last.lost y (lawWith_inv lost _ hr y hy)).trans (mean_const ..), fun a _ _ h => ih a h⟩

end Glaze.Game.At228.Argument
