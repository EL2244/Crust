import Glaze.Statement.Chain
import Common.Tools.Hybrid
/-! # Glaze: bounds on single calls multiply along a run

Both proofs go by induction on the program, with the credit of the present state as a factor on the first chance. -/
noncomputable section
namespace Glaze.Proof
open Common
open scoped ENNReal

variable {Q σ : Type} {R : Q → Type} {g g' : (x : Q) → σ → PMF (R x × σ)} {opens releases : Q → Bool}
  {credit : σ → ℝ≥0∞} {dead : σ → Prop} {w : (x : Q) → σ → R x × σ → ℝ≥0∞} {k M : ℝ≥0∞} {α : ℝ}

lemma pow_split (k : ℝ≥0∞) (b : Bool) {a : ℕ} (h : b.toNat ≤ a) : k ^ a = (if b then k else 1) * k ^ (a - b.toNat) := by
  cases b
  · simp
  · obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by simp at h; omega⟩
    simp [pow_succ']

/-- After a final abort of the first host there is no win. -/
lemma dead_mean (keep : ∀ x s, dead s → ∀ a ∈ (g x s).support, dead a.2) (A : Prog Q R Prop) {s : σ} (h : dead s) :
    mean (lawWith g A s) (fun r => ind (r.1 ∧ ¬ dead r.2)) = 0 :=
  (mean_ind_eq_zero _ _).2 fun r hr c => c.2 (lawWith_keeps keep A s h r hr)

/-- One call moves the mean from the first host to the second. -/
lemma call_le {x : Q} {s : σ} {κ : ℝ≥0∞}
    (step : ∀ a, ¬ dead a.2 → credit s * g x s a ≤ κ * w x s a * credit a.2 * g' x s a)
    (m : R x × σ → ℝ≥0∞) (hm : ∀ a, dead a.2 → m a = 0) : credit s * mean (g x s) m ≤ κ * mean (g' x s) fun a => w x s a * (credit a.2 * m a) := by
  unfold mean
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases d : dead a.2
  · simp [hm a d]
  rw [← mul_assoc]
  exact (mul_le_mul_left (step a d) _).trans (le_of_eq (by ring))

lemma run_holder (ha : 1 < α) (k1 : 1 ≤ k) (M1 : 1 ≤ M) (c1 : ∀ s, credit s ≤ 1)
    (keep : ∀ x s, dead s → ∀ a ∈ (g x s).support, dead a.2)
    (step : ∀ x s a, ¬ dead a.2 → credit s * g x s a ≤ (if opens x then k else 1) * w x s a * credit a.2 * g' x s a)
    (mom : ∀ x s, mean (g' x s) (fun a => w x s a ^ α) ≤ if releases x then M else 1) (A : Prog Q R Prop) :
    ∀ s a b, Law.Calls opens A a → Law.Calls releases A b →
      credit s * mean (lawWith g A s) (fun r => ind (r.1 ∧ ¬ dead r.2)) ≤
        k ^ a * (M ^ b) ^ α⁻¹ * mean (lawWith g' A s) (fun r => ind (r.1 ∧ ¬ dead r.2)) ^ (1 - α⁻¹) := by
  have a0 : 0 < α := by linarith
  have t0 : 0 < α⁻¹ := inv_pos.2 a0
  have t1 : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  induction A with
  | ret p =>
    intro s a b _ _
    simp only [lawWith, mean_pure]
    by_cases hp : p ∧ ¬ dead s
    · rw [ind_pos hp, mul_one, ENNReal.one_rpow, mul_one]
      exact (c1 s).trans (one_le_mul (one_le_pow₀ k1) (ENNReal.one_le_rpow (one_le_pow₀ M1) t0))
    · rw [ind_neg hp, mul_zero]; exact zero_le
  | draw d f ih =>
    intro s a b ca cb
    simp only [lawWith, mean_bind]
    rw [← mean_mul]
    refine (mean_mono d fun y hy => ih y s a b (ca y hy) (cb y hy)).trans ?_
    rw [mean_mul]
    exact mul_le_mul_right (mean_rpow_le d _ (by linarith) (by linarith)) _
  | ask x f ih =>
    intro s a b ca cb
    simp only [lawWith, mean_bind]
    refine (call_le (step x s) _ fun a d => dead_mean keep _ d).trans ?_
    have h1 : mean (g' x s) (fun r => w x s r * (credit r.2 * mean (lawWith g (f r.1) r.2) fun r => ind (r.1 ∧ ¬ dead r.2))) ≤
        mean (g' x s) fun r => k ^ (a - (opens x).toNat) * (M ^ (b - (releases x).toNat)) ^ α⁻¹ *
          ((w x s r ^ α) ^ α⁻¹ * mean (lawWith g' (f r.1) r.2) (fun r => ind (r.1 ∧ ¬ dead r.2)) ^ (1 - α⁻¹)) := by
      refine mean_mono _ fun r _ => (mul_le_mul_right (ih r.1 r.2 _ _ (ca.2 r.1) (cb.2 r.1)) _).trans (le_of_eq ?_)
      rw [← ENNReal.rpow_mul (w x s r), mul_inv_cancel₀ a0.ne', ENNReal.rpow_one]; ring
    rw [mean_mul] at h1
    have h2 := holder_mean (g' x s) (fun r => w x s r ^ α)
      (fun r => mean (lawWith g' (f r.1) r.2) fun r => ind (r.1 ∧ ¬ dead r.2)) t0 t1
    have h3 := ENNReal.rpow_le_rpow (mom x s) t0.le
    refine (mul_le_mul_right (h1.trans (mul_le_mul_right (h2.trans (mul_le_mul_left h3 _)) _)) _).trans (le_of_eq ?_)
    rw [pow_split k (opens x) ca.1, pow_split M (releases x) cb.1, ENNReal.mul_rpow_of_nonneg _ _ t0.le]
    ring

lemma run_ratio (k1 : 1 ≤ k) (c1 : ∀ s, credit s ≤ 1)
    (keep : ∀ x s, dead s → ∀ a ∈ (g x s).support, dead a.2)
    (step : ∀ x s a, ¬ dead a.2 → credit s * g x s a ≤ (if opens x then k else 1) * 1 * credit a.2 * g' x s a)
    (A : Prog Q R Prop) :
    ∀ s a, Law.Calls opens A a →
      credit s * mean (lawWith g A s) (fun r => ind (r.1 ∧ ¬ dead r.2)) ≤ k ^ a * mean (lawWith g' A s) (fun r => ind (r.1 ∧ ¬ dead r.2)) := by
  induction A with
  | ret p =>
    intro s a _
    simp only [lawWith, mean_pure]
    exact mul_le_mul_left ((c1 s).trans (one_le_pow₀ k1)) _
  | draw d f ih =>
    intro s a ca
    simp only [lawWith, mean_bind]
    rw [← mean_mul, ← mean_mul]
    exact mean_mono d fun y hy => ih y s a (ca y hy)
  | ask x f ih =>
    intro s a ca
    simp only [lawWith, mean_bind]
    refine (call_le (w := fun _ _ _ => 1) (step x s) _ fun a d => dead_mean keep _ d).trans ?_
    rw [pow_split k (opens x) ca.1, mul_assoc, ← mean_mul _ (k ^ _)]
    exact mul_le_mul_right (mean_mono _ fun r _ => by rw [one_mul]; exact ih r.1 r.2 _ (ca.2 r.1)) _

lemma map_fst_true {τ : Type} (p : PMF (Prop × τ)) : p.map Prod.fst True = mean p fun r => ind r.1 := by
  rw [← mean_ind_true, mean_map]

lemma map_alive_true {τ : Type} (d : τ → Prop) (p : PMF (Prop × τ)) :
    p.map (fun a => a.1 ∧ ¬ d a.2) True = mean p fun r => ind (r.1 ∧ ¬ d r.2) := by
  rw [← mean_ind_true, mean_map]

theorem product : Product := by
  intro r k M w α Qa Qs ha k1 M1 ⟨ca, cb, c0, c1, keep, step⟩ mom
  have := run_holder ha k1 M1 c1 keep step mom r.prog r.start Qa Qs ca cb
  rwa [c0, one_mul, ← map_alive_true, ← map_alive_true] at this

/-- With no weights, the first chance is at most `k^{Qa}` times the second. -/
theorem scaled (r : Run) {k : ℝ≥0∞} {Qa Qs : ℕ} (k1 : 1 ≤ k) (h : r.Steps k (fun _ _ _ => 1) Qa Qs) :
    r.first True ≤ k ^ Qa * r.second True := by
  obtain ⟨ca, -, c0, c1, keep, step⟩ := h
  have := run_ratio k1 c1 keep step r.prog r.start Qa ca
  rwa [c0, one_mul, ← map_alive_true, ← map_alive_true] at this

end Glaze.Proof
