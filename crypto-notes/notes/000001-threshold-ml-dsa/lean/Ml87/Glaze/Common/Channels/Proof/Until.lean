import Ml87.Glaze.Common.Tools.Coupled
import Ml87.Glaze.Common.Tools.Prog
-- A copy of `Common.Channels.Proof.Until`, cut to what is used here, with no constant changed.
/-! # Two hosts that agree until a bad event of the second -/
noncomputable section
namespace Common.Channels
open Classical Function
open scoped ENNReal
variable {Q σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}

theorem mean_lawWith_ret {α : Type} (a : α) (s : σ) (φ : α × σ → ℝ≥0∞) : mean (lawWith h (.ret a) s) φ = φ (a, s) :=
  mean_lawWith_pure h φ a s
theorem mean_lawWith_draw {α β : Type} (p : PMF β) (k : β → Prog Q R α) (s : σ) (φ : α × σ → ℝ≥0∞) :
    mean (lawWith h (.draw p k) s) φ = mean p fun b => mean (lawWith h (k b) s) φ := by rw [lawWith, mean_bind]
theorem mean_lawWith_ask {α : Type} (x : Q) (k : R x → Prog Q R α) (s : σ) (φ : α × σ → ℝ≥0∞) :
    mean (lawWith h (.ask x k) s) φ = mean (h x s) fun r => mean (lawWith h (k r.1) r.2) φ := by rw [lawWith, mean_bind]
/-- While no bad event has happened at the second host, both give the same answers. -/
theorem run_until {Inv : σ → τ → Prop} {Bad : τ → Prop} (stays : ∀ x t, Bad t → ∀ r ∈ (h' x t).support, Bad r.2)
    (step : ∀ x s t, Inv s t → Coupled (fun r r' => Bad r'.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (h x s) (h' x t))
    (p : Prog Q R Prop) {s : σ} {t : τ} (hs : Inv s t) :
    mean (lawWith h p s) (fun r => ind r.1) ≤ mean (lawWith h' p t) fun r => ind (r.1 ∨ Bad r.2) := by
  induction p generalizing s t with
  | ret a => rw [mean_lawWith_ret, mean_lawWith_ret]; exact ind_mono .inl
  | draw p k ih => rw [mean_lawWith_draw, mean_lawWith_draw]; exact mean_mono p fun b _ => ih b hs
  | ask x k ih =>
    rw [mean_lawWith_ask, mean_lawWith_ask]
    refine (step x s t hs _ _ (fun _ => mean_ind_le_one _ _) ?_).trans_eq (by rw [one_mul, add_zero])
    rintro r r' (b | ⟨e, i⟩)
    · exact (mean_ind_le_one _ _).trans (le_mean _ fun u hu => (ind_pos (.inr (lawWith_inv stays _ b u hu))).ge)
    · rw [← e]; exact ih r.1 i
end Common.Channels
