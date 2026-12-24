import Ml87.Common.Tools.StatDistBind
-- A copy of `Common.Tools.Ratio` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Bounds on the ratio of masses -/
noncomputable section
namespace Common
open Classical Finset Function
open scoped ENNReal
variable {β γ : Type} {k k' : ℝ≥0∞} {p p' p'' : PMF β}

theorem RatioLe.refl (p : PMF β) : RatioLe 1 p p := fun _ => (one_mul _).ge
theorem RatioLe.mono (h : RatioLe k p p') (l : k ≤ k') : RatioLe k' p p' := fun x => (h x).trans (mul_le_mul_left l _)
theorem RatioLe.mean_le (h : RatioLe k p p') (φ : β → ℝ≥0∞) : mean p φ ≤ k * mean p' φ :=
  mean_law_le h φ
theorem RatioLe.one_le (h : RatioLe k p p') : 1 ≤ k := by
  have := h.mean_le fun _ => 1
  rwa [mean_const, mean_const, mul_one] at this
theorem ratioLe_of_means (h : ∀ φ : β → ℝ≥0∞, (∀ b, φ b ≤ 1) → mean p φ ≤ k * mean p' φ) : RatioLe k p p' := fun x => by
  simpa only [mean_ind_eq] using h (fun b => ind (b = x)) fun b => ind_le_one _
theorem RatioLe.bind {f f' : β → PMF γ} (h : RatioLe k p p') (h' : ∀ b ∈ p.support, RatioLe k' (f b) (f' b)) :
    RatioLe (k * k') (p.bind f) (p'.bind f') := ratioLe_of_means fun φ _ => by
  rw [mean_bind, mean_bind, mul_comm k, mul_assoc]
  refine (mean_mono _ fun b hb => (h' b hb).mean_le φ).trans ?_
  rw [mean_mul]; exact mul_le_mul_right (h.mean_le _) _
theorem RatioLe.bind_left (h : RatioLe k p p') (f : β → PMF γ) : RatioLe k (p.bind f) (p'.bind f) := by
  simpa using h.bind (f := f) (f' := f) fun _ _ => .refl _
theorem RatioLe.map (h : RatioLe k p p') (f : β → γ) : RatioLe k (p.map f) (p'.map f) := h.bind_left _
theorem ratioLe_each : ∀ (n : ℕ) (p p' : Fin n → PMF β) (k : Fin n → ℝ≥0∞), (∀ i, RatioLe (k i) (p i) (p' i)) →
    RatioLe (∏ i, k i) (each n p) (each n p')
  | 0, _, _, _, _ => fun x => by simp [each]
  | n + 1, p, p', k, h => by
    rw [each_cons, each_cons, Fin.prod_univ_succ]
    exact (h 0).bind fun b _ => (ratioLe_each n _ _ _ fun i => h i.succ).map _
theorem ratioLe_each_pow (n : ℕ) {p p' : Fin n → PMF β} (h : ∀ i, RatioLe k (p i) (p' i)) :
    RatioLe (k ^ n) (each n p) (each n p') := by simpa using ratioLe_each n p p' (fun _ => k) h
theorem ratioLe_indep₂ {p1 p1' : Fin (7 * 256) → PMF ℤ} {p2 p2' : Fin (8 * 256) → PMF ℤ}
    (h1 : ∀ i, RatioLe k (p1 i) (p1' i)) (h2 : ∀ i, RatioLe k' (p2 i) (p2' i)) :
    RatioLe (k ^ 1792 * k' ^ 2048) (indep₂ p1 p2) (indep₂ p1' p2') :=
  (ratioLe_each_pow _ h1).bind fun _ _ => (ratioLe_each_pow _ h2).map _
end Common
