import Common.Tools.Law

/-! # A host whose hidden state is a function of a fixed draw

The state of the first host is `g ω` for a draw `ω` from one distribution, and each answer of the second host chooses the next
function. A uniform table may be moved by a multiple that makes an answer uniform (`mean_shift`). -/
noncomputable section
namespace Pingo.Game
open Common
open scoped ENNReal
variable {Q α σ τ Ω : Type} {R : Q → Type}

theorem run_mix {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (ν : PMF Ω) {Rel : (Ω → σ) → τ → Prop}
    (step : ∀ x g t, Rel g t → ∃ κ : R x × τ → Ω → σ, (∀ r ∈ (h' x t).support, Rel (κ r) r.2) ∧
      ∀ F : R x × σ → ℝ≥0∞, mean ν (fun ω => mean (h x (g ω)) F) = mean (h' x t) fun r => mean ν fun ω => F (r.1, κ r ω))
    {φ : α × σ → ℝ≥0∞} {φ' : α × τ → ℝ≥0∞} (last : ∀ a g t, Rel g t → ∀ ω, φ (a, g ω) = φ' (a, t)) (p : Prog Q R α)
    {g : Ω → σ} {t : τ} (ht : Rel g t) : mean ν (fun ω => mean (lawWith h p (g ω)) φ) = mean (lawWith h' p t) φ' := by
  induction p generalizing g t with
  | ret a => simp only [lawWith, mean_pure, last a g t ht, mean_const]
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm]
    exact congrArg _ (funext fun b => ih b ht)
  | ask x k ih =>
    obtain ⟨κ, keep, e⟩ := step x g t ht
    simp only [lawWith, mean_bind]
    rw [e fun r => mean (lawWith h (k r.1) r.2) φ]
    exact mean_congr _ fun r hr => ih r.1 (keep r hr)

/-- If moving the table by `e d` moves the answer by `d`, then the answer is uniform and may be drawn first. -/
theorem mean_shift {Φ A : Type} [AddCommGroup Φ] [Fintype Φ] [AddCommGroup A] [Fintype A] (a : Φ → A) (e : A → Φ)
    (he : ∀ φ d, a (φ + e d) = a φ + d) (F : A → Φ → ℝ≥0∞) :
    mean (unif Φ) (fun φ => F (a φ) φ) = mean (unif A) fun v => mean (unif Φ) fun φ => F v (φ + e (v - a φ)) := by
  rw [mean_comm]
  have (φ : Φ) : mean (unif A) (fun v => F v (φ + e (v - a φ))) = mean (unif A) fun d => F (a (φ + e d)) (φ + e d) := by
    rw [← mean_unif_equiv (Equiv.addLeft (a φ))]; simp [he]
  simp only [this]
  rw [mean_comm, ← mean_const (unif A) (mean (unif Φ) _)]
  exact congrArg _ (funext fun d => (mean_unif_equiv (Equiv.addRight (e d)) fun φ => F (a φ) φ).symm)
end Pingo.Game
