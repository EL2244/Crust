import Common.Tools.Renyi
import Common.Tools.Hybrid
import Common.KeyOnly.Statement.Stages

/-! # A bound along a run, with a budget that the state holds -/
noncomputable section
namespace MoulinCores.Tests
open Common Common.KeyOnly Classical
open scoped ENNReal
variable {Q α σ : Type} {R : Q → Type}

/-- If each call passes a bound of the form `Φ` on from the next states to the present one, then it holds for a whole run. -/
theorem run_bound {H G : (x : Q) → σ → PMF (R x × σ)} {Φ : ℕ → ℝ≥0∞ → ℝ≥0∞} (left : σ → ℕ) (Inv : σ → Prop)
    (base : ∀ n y, y ≤ 1 → y ≤ Φ n y)
    (jensen : ∀ n (β : Type) (p : PMF β) (g : β → ℝ≥0∞), mean p (fun b => Φ n (g b)) ≤ Φ n (mean p g))
    (step : ∀ x s, Inv s → ∀ f g : R x × σ → ℝ≥0∞, (∀ r, f r ≤ 1) → (∀ r, Inv r.2 → f r ≤ Φ (left r.2) (g r)) →
      mean (H x s) f ≤ Φ (left s) (mean (G x s) g))
    {φ : α × σ → ℝ≥0∞} (hφ : ∀ r, φ r ≤ 1) (D : Prog Q R α) :
    ∀ s, Inv s → mean (lawWith H D s) φ ≤ Φ (left s) (mean (lawWith G D s) φ) := by
  induction D with
  | ret a => intro s _; simp only [lawWith_ret, mean_pure]; exact base _ _ (hφ _)
  | draw p k ih =>
    intro s hs
    simp only [lawWith, mean_bind]
    exact (mean_mono p fun b _ => ih b s hs).trans (jensen _ _ p _)
  | ask x k ih =>
    intro s hs
    simp only [lawWith, mean_bind]
    exact step x s hs _ _ (fun r => mean_le_one _ hφ) fun r hr => ih r.1 r.2 hr

/-- Hölder's inequality against a distribution, for a weight with a finite moment. -/
theorem weight_holder {β : Type} {a : ℝ} (ha : 1 < a) (w : β → ℝ≥0∞) (p : PMF β) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (h : ∑' y, w y ^ a / p y ^ (a - 1) ≤ M) (g : β → ℝ≥0∞) :
    ∑' y, w y * g y ^ (1 - a⁻¹) ≤ M ^ a⁻¹ * mean p g ^ (1 - a⁻¹) := by
  have a0 : 0 < a := by linarith
  have i0 : 0 < a⁻¹ := inv_pos.2 a0
  have i1 : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  have e (y) : w y ^ a / p y ^ (a - 1) = w y ^ a * p y ^ (1 - a) := by
    rw [div_eq_mul_inv, ← ENNReal.rpow_neg, neg_sub]
  simp only [e] at h
  calc ∑' y, w y * g y ^ (1 - a⁻¹)
      ≤ ∑' y, (w y ^ a * p y ^ (1 - a)) ^ a⁻¹ * (p y * g y) ^ (1 - a⁻¹) := by
        refine ENNReal.tsum_le_tsum fun y => ?_
        rw [ENNReal.mul_rpow_of_nonneg (p y) (g y) (by linarith), ← mul_assoc]
        refine mul_le_mul_left ?_ _
        exact (root_term ha (w y) (p.apply_ne_top y)).resolve_right fun t =>
          hM (top_le_iff.1 (t.2 ▸ (ENNReal.le_tsum y).trans h))
    _ ≤ _ := (holder _ _ i0 i1).trans (mul_le_mul_left (ENNReal.rpow_le_rpow h i0.le) _)

/-- From a bound on means to a bound between runs whose event is the result. -/
theorem bounded_of_mean {τ τ' : Type} {H : (x : Q) → τ → PMF (R x × τ)} {G : (x : Q) → τ' → PMF (R x × τ')} {s : τ} {s' : τ'}
    {Φ : ℝ≥0∞ → ℝ≥0∞} {Ψ : ℝ → ℝ} (hΨ : ∀ y, y ≤ 1 → Φ y ≤ .ofReal (Ψ y.toReal)) (h0 : ∀ y, 0 ≤ y → 0 ≤ Ψ y)
    (h : ∀ D : Prog Q R Prop, mean (lawWith H D s) (fun r => ind r.1) ≤ Φ (mean (lawWith G D s') fun r => ind r.1)) :
    Bounded (α := Prop) ⟨τ, H, s, (·.1)⟩ ⟨τ', G, s', (·.1)⟩ Ψ := by
  intro D
  have := (h D).trans (hΨ _ (mean_ind_le_one ..))
  simp only [mean_ind] at this
  exact ENNReal.toReal_le_of_le_ofReal (h0 _ ENNReal.toReal_nonneg) this

end MoulinCores.Tests
