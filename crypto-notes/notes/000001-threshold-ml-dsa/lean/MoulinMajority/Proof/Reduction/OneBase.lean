import Moulin.Proof.Chain.OneBase
open Common.Hop
noncomputable section
namespace MoulinMajority.OnBytes
open Moulin.Proof Moulin.Proof.OneKey
open Classical Function Shared.Games Common Shared.Gauss
open scoped ENNReal
variable {Q α β γ σ τ Y Z ι : Type} {R : Q → Type}

variable {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
theorem val_le_lost (Rel : σ → τ → Prop) (Lost : σ → Prop) (stay : ∀ x s, Lost s → ∀ r ∈ (h x s).support, Lost r.2)
    (lost : ∀ a s, Lost s → fin a s = 0) (last : ∀ a s t, Rel s t → fin a s ≤ fin' a t)
    (step : ∀ x s t (F : R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), Rel s t → (∀ r, Lost r.2 → F r = 0) →
      (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) → avg (h x s) F ≤ avg (h' x t) F')
    (p : Prog Q R α) : ∀ s t, Rel s t → val h fin p s ≤ val h' fin' p t := by
  have zero (p : Prog Q R α) : ∀ s, Lost s → val h fin p s = 0 := by
    induction p with
    | ret a => exact fun s b => (val_ret ..).trans (lost a s b)
    | draw q k ih => exact fun s b => by rw [val_draw]; simp [ih _ s b, avg]
    | ask x k ih =>
      intro s b; rw [val_ask]
      exact le_antisymm ((avg_le_avg fun r hr => (ih r.1 r.2 (stay x s b r hr)).le).trans (avg_const ..).le) zero_le
  induction p with
  | ret a => intro s t e; rw [val_ret, val_ret]; exact last a s t e
  | draw q k ih => intro s t e; rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s t e
  | ask x k ih =>
    intro s t e; rw [val_ask, val_ask]
    exact step x s t _ _ e (fun r hr => zero _ _ hr) fun r s' t' e' => ih r s' t' e'
theorem val_late {hE : Y → (x : Q) → σ → PMF (R x × σ)} (q : PMF Y) (Inv Spent : σ → Prop)
    (keep : ∀ x s, Inv s → (∀ r ∈ (h x s).support, Inv r.2) ∧ ∀ y, ∀ r ∈ (hE y x s).support, Inv r.2)
    (stay : ∀ x s, Inv s → Spent s → (∀ y, hE y x s = h x s) ∧ ∀ r ∈ (h x s).support, Spent r.2)
    (step : ∀ x s, Inv s → ¬ Spent s → (∀ y, hE y x s = h x s) ∨
      (h x s = q.bind (hE · x s) ∧ ∀ y, ∀ r ∈ (hE y x s).support, Spent r.2))
    (p : Prog Q R α) (s : σ) (hs : Inv s) : val h fin p s = avg q fun y => val (hE y) fin p s := by
  have same (p : Prog Q R α) : ∀ s, Inv s → Spent s → ∀ y, val (hE y) fin p s = val h fin p s := by
    induction p with
    | ret a => intro s _ _ y; rw [val_ret, val_ret]
    | draw q' k ih => intro s i b y; rw [val_draw, val_draw]; exact congrArg _ (funext fun c => ih c s i b y)
    | ask x k ih =>
      intro s i b y; rw [val_ask, val_ask, (stay x s i b).1 y]
      exact avg_congr_on fun r hr => ih r.1 r.2 ((keep x s i).1 r hr) ((stay x s i b).2 r hr) y
  induction p generalizing s with
  | ret a => simp only [val_ret]; exact (avg_const ..).symm
  | draw q' k ih => simp only [val_draw]; rw [avg_swap]; exact congrArg _ (funext fun c => ih c s hs)
  | ask x k ih =>
    by_cases b : Spent s
    · simp only [same _ s hs b]; exact (avg_const ..).symm
    · rcases step x s hs b with e | ⟨e, sp⟩
      · simp only [val_ask, e]
        rw [avg_swap]
        exact avg_congr_on fun r hr => ih r.1 r.2 ((keep x s hs).1 r hr)
      · rw [val_ask, e, avg_bind']; simp only [val_ask]
        exact congrArg _ (funext fun y => avg_congr_on fun r hr =>
          (same _ r.2 ((keep x s hs).2 y r hr) (sp y r hr) y).symm)

end MoulinMajority.OnBytes
