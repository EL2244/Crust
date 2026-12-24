import Rime.Proof.Tools.PrimLaw
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Last
open Classical Function Common Rime.Tool.Hyb
open scoped ENNReal
variable {Q α β σ τ : Type} {R : Q → Type}

theorem avg_mono_on (p : PMF β) {φ ψ : β → ℝ≥0∞} (h : ∀ b ∈ p.support, φ b ≤ ψ b) : avg p φ ≤ avg p ψ := by
  refine ENNReal.tsum_le_tsum fun b => ?_
  by_cases hb : b ∈ p.support
  · exact mul_le_mul' le_rfl (h b hb)
  · simp [(PMF.mem_support_iff p b).not.mp hb |> not_not.mp]
theorem avg_congr_on (p : PMF β) {φ ψ : β → ℝ≥0∞} (h : ∀ b ∈ p.support, φ b = ψ b) : avg p φ = avg p ψ :=
  le_antisymm (avg_mono_on p fun b hb => (h b hb).le) (avg_mono_on p fun b hb => (h b hb).ge)

variable {h h' : (x : Q) → σ → PMF (R x × σ)}
theorem val_add (f g : α → σ → ℝ≥0∞) (p : Prog Q R α) (s : σ) :
    val h (fun a t => f a t + g a t) p s = val h f p s + val h g p s := by
  induction p generalizing s with
  | ret a => simp
  | draw p k ih => simp [ih, avg_add]
  | ask x k ih => simp [ih, avg_add]
theorem val_mono_inv {f g : α → σ → ℝ≥0∞} (Inv : σ → Prop) (keep : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2)
    (le : ∀ a s, Inv s → f a s ≤ g a s) (p : Prog Q R α) {s : σ} (hs : Inv s) : val h f p s ≤ val h g p s := by
  induction p generalizing s with
  | ret a => simpa using le a s hs
  | draw p k ih => simp only [val_draw]; exact avg_mono _ fun b => ih b hs
  | ask x k ih => simp only [val_ask]; exact avg_mono_on _ fun r hr => ih _ (keep x s hs r hr)
theorem val_congr_inv {f g : α → σ → ℝ≥0∞} (Inv : σ → Prop) (keep : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2)
    (eqh : ∀ x s, Inv s → h x s = h' x s) (eq : ∀ a s, Inv s → f a s = g a s) (p : Prog Q R α) {s : σ} (hs : Inv s) :
    val h f p s = val h' g p s := by
  induction p generalizing s with
  | ret a => simpa using eq a s hs
  | draw p k ih => simp only [val_draw]; exact congrArg _ (funext fun b => ih b hs)
  | ask x k ih =>
    simp only [val_ask]; rw [← eqh x s hs]; exact avg_congr_on _ fun r hr => ih _ (keep x s hs r hr)
theorem val_const {f : α → σ → ℝ≥0∞} (c : ℝ≥0∞) (P : σ → Prop) (keep : ∀ x s, P s → ∀ r ∈ (h x s).support, P r.2)
    (eq : ∀ a s, P s → f a s = c) (p : Prog Q R α) {s : σ} (hs : P s) : val h f p s = c := by
  induction p generalizing s with
  | ret a => simpa using eq a s hs
  | draw p k ih => simp only [val_draw]; rw [← avg_const p c]; exact congrArg _ (funext fun b => ih b hs)
  | ask x k ih =>
    simp only [val_ask]; rw [← avg_const (h x s) c]; exact avg_congr_on _ fun r hr => ih _ (keep x s hs r hr)
theorem val_erase {h : (x : Q) → τ → PMF (R x × τ)} {h₀ : (x : Q) → σ → PMF (R x × σ)} (π : τ → σ)
    (step : ∀ x t (G : R x × σ → ℝ≥0∞), avg (h x t) (fun r => G (r.1, π r.2)) = avg (h₀ x (π t)) G)
    (fin : α → σ → ℝ≥0∞) (p : Prog Q R α) (t : τ) : val h (fun a t => fin a (π t)) p t = val h₀ fin p (π t) := by
  induction p generalizing t with
  | ret a => simp
  | draw p k ih => simp [ih]
  | ask x k ih => simp only [val_ask, ih]; exact step x t fun r => val h₀ fin (k r.1) r.2

theorem val_congr_dead {f : α → σ → ℝ≥0∞} (Inv Dead : σ → Prop) (dh : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2)
    (dh' : ∀ x s, Dead s → ∀ r ∈ (h' x s).support, Dead r.2) (zero : ∀ a s, Dead s → f a s = 0)
    (keep : ∀ x s, Inv s → ¬ Dead s → ∀ r ∈ (h x s).support, Inv r.2)
    (step : ∀ x s, Inv s → ¬ Dead s → ∀ F : R x × σ → ℝ≥0∞, (∀ r, Dead r.2 → F r = 0) → avg (h x s) F = avg (h' x s) F)
    (p : Prog Q R α) {s : σ} (hs : Inv s) : val h f p s = val h' f p s := by
  induction p generalizing s with
  | ret a => simp
  | draw p k ih => simp only [val_draw]; exact congrArg _ (funext fun b => ih b hs)
  | ask x k ih =>
    by_cases hd : Dead s
    · rw [val_const 0 Dead dh zero _ hd, val_const 0 Dead dh' zero _ hd]
    · simp only [val_ask]
      rw [← step x s hs hd (fun r => val h' f (k r.1) r.2) fun r hr => val_const 0 Dead dh' zero _ hr]
      refine avg_congr_on _ fun r hr => ?_
      by_cases hr' : Dead r.2
      · rw [val_const 0 Dead dh zero _ hr', val_const 0 Dead dh' zero _ hr']
      · exact ih _ (keep x s hs hd r hr)
theorem val_sum {ι : Type} (S : Finset ι) (f : ι → α → σ → ℝ≥0∞) (p : Prog Q R α) (s : σ) :
    val h (fun a t => ∑ i ∈ S, f i a t) p s = ∑ i ∈ S, val h (f i) p s := by
  induction S using Finset.induction_on with
  | empty => simpa using val_const (h := h) (f := fun _ _ => 0) 0 (fun _ => True) (fun _ _ _ _ _ => trivial) (fun _ _ _ => rfl) p trivial
  | insert i S hi ih => simp only [Finset.sum_insert hi, val_add, ih]
end Rime.Estimates.Repair.Last
