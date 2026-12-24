import Common.Hops.Statement.Layers
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Share
open Classical Common
open scoped ENNReal
variable {Q α σ τ : Type} {R : Q → Type}
theorem val_ret (h : (x : Q) → σ → PMF (R x × σ)) (fin : α → σ → ℝ≥0∞) (a : α) (s : σ) : val h fin (.ret a) s = fin a s :=
  avg_pure _ _
theorem val_draw {β : Type} (h : (x : Q) → σ → PMF (R x × σ)) (fin : α → σ → ℝ≥0∞) (p : PMF β) (k : β → Prog Q R α) (s : σ) :
    val h fin (.draw p k) s = avg p fun b => val h fin (k b) s := avg_bind _ _ _
theorem val_ask (h : (x : Q) → σ → PMF (R x × σ)) (fin : α → σ → ℝ≥0∞) (x : Q) (k : R x → Prog Q R α) (s : σ) :
    val h fin (.ask x k) s = avg (h x s) fun r => val h fin (k r.1) r.2 := avg_bind _ _ _
theorem avg_le_avg {β : Type} (p : PMF β) {f g : β → ℝ≥0∞} (h : ∀ b ∈ p.support, f b ≤ g b) : avg p f ≤ avg p g :=
  ENNReal.tsum_le_tsum fun b => by
    by_cases hb : b ∈ p.support
    · exact mul_le_mul_right (h b hb) _
    · rw [(PMF.apply_eq_zero_iff p b).2 hb, zero_mul, zero_mul]
theorem avg_zero {β : Type} (p : PMF β) {f : β → ℝ≥0∞} (h : ∀ b ∈ p.support, f b = 0) : avg p f = 0 :=
  le_antisymm ((avg_le_avg p (g := fun _ => 0) fun b hb => (h b hb).le).trans (by simp [avg])) bot_le
variable {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
theorem val_dead (Dead : σ → Prop) (last : ∀ a s, Dead s → fin a s = 0)
    (keep : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2) (p : Prog Q R α) : ∀ s, Dead s → val h fin p s = 0 := by
  induction p with
  | ret a => intro s d; rw [val_ret, last a s d]
  | draw p k ih => intro s d; rw [val_draw]; exact avg_zero _ fun b _ => ih b s d
  | ask x k ih => intro s d; rw [val_ask]; exact avg_zero _ fun r hr => ih r.1 r.2 (keep x s d r hr)
theorem val_le_dead (Rel : σ → τ → Prop) (Dead : σ → Prop) (dead : ∀ a s, Dead s → fin a s = 0)
    (keep : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2) (last : ∀ a s t, Rel s t → fin a s ≤ fin' a t)
    (step : ∀ x s t (F : R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), Rel s t → (∀ r s', Dead s' → F (r, s') = 0) →
      (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) → avg (h x s) F ≤ avg (h' x t) F')
    (p : Prog Q R α) : ∀ s t, Rel s t → val h fin p s ≤ val h' fin' p t := by
  induction p with
  | ret a => intro s t r; rw [val_ret, val_ret]; exact last a s t r
  | draw p k ih => intro s t r; rw [val_draw, val_draw]; exact avg_le_avg _ fun b _ => ih b s t r
  | ask x k ih =>
    intro s t r; rw [val_ask, val_ask]
    exact step x s t _ _ r (fun y s' d => val_dead Dead dead keep (k y) s' d) fun y s' t' r' => ih y s' t' r'
end Rime.Mldsa87.MaskedForm.Share
