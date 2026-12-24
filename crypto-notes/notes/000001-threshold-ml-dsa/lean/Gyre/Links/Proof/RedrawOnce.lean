import Gyre.Links.Proof.Walk
import Common.Tools.Mean
/-! # A value that is read once may be drawn when it is read -/
noncomputable section
namespace Gyre.Links.Shape
open Common Classical Function
open scoped ENNReal
variable {Q α σ ι X : Type} {R : Q → Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]

theorem mean_split (n : ι) (f : X → ℝ≥0∞) (G : (ι → X) → ℝ≥0∞) (hG : ∀ ω c, G (update ω n c) = G ω) :
    mean (unif (ι → X)) (fun ω => f (ω n) * G ω) = mean (unif X) f * mean (unif (ι → X)) G := by
  let e : (ι → X) × X ≃ (ι → X) × X := ⟨fun y => (update y.1 n y.2, y.1 n), fun y => (update y.1 n y.2, y.1 n),
    fun y => by simp, fun y => by simp⟩
  have h := mean_unif_equiv e fun y => f (y.1 n) * G y.1
  rw [mean_unif_prod, mean_unif_prod] at h
  simp only [mean_const, e, Equiv.coe_fn_mk, update_self, hG] at h
  rw [← h]
  simp only [mean_mul_const, mean_mul]
theorem mean_tsum {β γ : Type} (l : PMF β) (g : β → γ → ℝ≥0∞) : mean l (fun a => ∑' r, g a r) = ∑' r, mean l (g · r) := by
  simp only [mean, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
theorem once (h : (x : Q) → σ → X → PMF (R x × σ)) (idx : Q → Option ι) (c₀ : X) (Inv : σ → Prop) (used : σ → ι → Prop)
    (h0 : ∀ x s, idx x = none → ∀ c c', h x s c = h x s c')
    (h1 : ∀ x s n, idx x = some n → used s n → ∀ c c', h x s c = h x s c')
    (h2 : ∀ x s n, idx x = some n → ∀ r, ¬ used r.2 n → ∀ c c', h x s c r = h x s c' r)
    (h3 : ∀ x s c, Inv s → ∀ r ∈ (h x s c).support, Inv r.2 ∧ ∀ n, used s n → used r.2 n)
    (p : Prog Q R α) (φ : α × σ → ℝ≥0∞) {s : σ} (hs : Inv s) :
    mean (unif (ι → X)) (fun ω => mean (lawWith (fun x s => h x s ((idx x).elim c₀ ω)) p s) φ) =
      mean (lawWith (fun x s => (unif X).bind (h x s)) p s) φ := by
  have blind (p : Prog Q R α) : ∀ s, Inv s → ∀ n, used s n → ∀ ω c,
      lawWith (fun x s => h x s ((idx x).elim c₀ (update ω n c))) p s = lawWith (fun x s => h x s ((idx x).elim c₀ ω)) p s :=
    fun s hs n hn ω c => lawWith_congr (Inv := fun s => Inv s ∧ used s n) (fun x s hs => by
      cases e : idx x with
      | none => rfl
      | some k =>
        by_cases hk : k = n
        · exact h1 x s k e (hk ▸ hs.2) _ _
        · simp [update_of_ne hk]) (fun x s hs r hr => (h3 x s _ hs.1 r hr).imp id fun h => h n hs.2) p ⟨hs, hn⟩
  induction p generalizing s with
  | ret a => simp [lawWith]
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm]; exact congrArg _ (funext fun b => ih b hs)
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    have sum (l : PMF (R x × σ)) (g : R x × σ → ℝ≥0∞) : mean l g = ∑' r, l r * g r := rfl
    have key (r : R x × σ) : mean (unif (ι → X)) (fun ω => h x s ((idx x).elim c₀ ω) r *
        mean (lawWith (fun x s => h x s ((idx x).elim c₀ ω)) (k r.1) r.2) φ) =
        mean (unif X) (fun c => h x s c r * mean (lawWith (fun x s => (unif X).bind (h x s)) (k r.1) r.2) φ) := by
      by_cases hr : ∃ c, r ∈ (h x s c).support
      swap
      · have z (c) : h x s c r = 0 := by by_contra e; exact hr ⟨c, e⟩
        simp [z]
      obtain ⟨c, hc⟩ := hr
      rw [← ih r.1 (h3 x s c hs r hc).1]
      have const (e : ∀ c c', h x s c r = h x s c' r) : _ = _ := show mean (unif (ι → X)) (fun ω => h x s ((idx x).elim c₀ ω) r *
          mean (lawWith (fun x s => h x s ((idx x).elim c₀ ω)) (k r.1) r.2) φ) = mean (unif X) (fun c => h x s c r *
          mean (unif (ι → X)) fun ω => mean (lawWith (fun x s => h x s ((idx x).elim c₀ ω)) (k r.1) r.2) φ) by
        simp only [e _ c, mean_mul, mean_const]
      cases e : idx x with
      | none => rw [e] at const; exact const fun c c' => by rw [h0 x s e c c']
      | some n =>
        by_cases hu : used r.2 n
        · rw [mean_mul_const]
          exact mean_split n (fun c => h x s c r) _ fun ω c' => by rw [blind (k r.1) r.2 (h3 x s c hs r hc).1 n hu ω c']
        · rw [e] at const; exact const (h2 x s n e r hu)
    simp only [sum (h x s _)]
    rw [mean_tsum, mean_tsum]
    exact tsum_congr key
end Gyre.Links.Shape
