import Ml87.Glaze.Common.Tools.Coupled
-- A copy of `Common.Channels.Proof.Par`, cut to what is used here, with no constant changed.
/-! # Chances of success under a host, and kernels between hosts -/
noncomputable section
namespace Common.Channels
open Classical Function
open scoped ENNReal
variable {Q σ τ ι α : Type} {R : Q → Type}

/-- The chance that the program returns true beside the host `h`. -/
def win (h : (x : Q) → σ → PMF (R x × σ)) (A : Prog Q R Prop) (s : σ) : ℝ≥0∞ := mean (lawWith h A s) fun r => ind r.1
variable (h : (x : Q) → σ → PMF (R x × σ))
theorem win_ret (a : Prop) (s : σ) : win h (.ret a) s = ind a := by rw [win, lawWith, mean_pure]
theorem win_draw (p : PMF α) (k : α → Prog Q R Prop) (s : σ) : win h (.draw p k) s = mean p fun b => win h (k b) s := by
  rw [win, lawWith, mean_bind]; rfl
theorem win_ask (x : Q) (k : R x → Prog Q R Prop) (s : σ) :
    win h (.ask x k) s = mean (h x s) fun r => win h (k r.1) r.2 := by rw [win, lawWith, mean_bind]; rfl
theorem win_le_one (A : Prog Q R Prop) (s : σ) : win h A s ≤ 1 := mean_le_one _ fun _ => ind_le_one _
theorem spent_zero (A : Prog Q R α) : A.Spent (fun _ => 0) 0 := by
  induction A with
  | ret a => trivial
  | draw p k ih => exact ih
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem kernel_eq (h' : (x : Q) → τ → PMF (R x × τ)) (K : τ → PMF σ) (Inv : τ → Prop)
    (step : ∀ x t, Inv t → (∀ F : R x × σ → ℝ≥0∞,
      mean (K t) (fun a => mean (h x a) F) = mean (h' x t) fun r => mean (K r.2) fun a => F (r.1, a)) ∧
      ∀ r ∈ (h' x t).support, Inv r.2) (A : Prog Q R α) (F : α → ℝ≥0∞) {t : τ} (ht : Inv t) :
    mean (K t) (fun a => mean (lawWith h A a) fun r => F r.1) = mean (lawWith h' A t) fun r => F r.1 := by
  induction A generalizing t with
  | ret a => simp only [lawWith, mean_pure, mean_const]
  | draw p k ih => simp only [lawWith, mean_bind]; rw [mean_comm]; exact mean_congr _ fun b _ => ih b ht
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    rw [(step x t ht).1 fun r => mean (lawWith h (k r.1) r.2) fun r => F r.1]
    exact mean_congr _ fun r m => ih r.1 ((step x t ht).2 r m)


end Common.Channels
