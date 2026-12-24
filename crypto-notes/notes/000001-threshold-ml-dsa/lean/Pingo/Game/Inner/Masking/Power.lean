import Common.Tools.Law
import Common.Tools.Renyi
import Common.Tools.Product

/-! # Bounds with a factor and a power

The form `x ≤ c * y ^ β` passes through means, through a change of distribution with a bounded Rényi moment, and through runs of a
program against two hosts whose states are drawn from related distributions. -/
noncomputable section
namespace Pingo.Game.Masking
open Common Finset Function
open scoped ENNReal
variable {Q α γ σ τ : Type} {R : Q → Type}

theorem mean_pow (P : PMF γ) {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1) {f g : γ → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ a ∈ P.support, f a ≤ c * g a ^ β) : mean P f ≤ c * mean P g ^ β :=
  (mean_mono P h).trans ((mean_mul ..).le.trans (by gcongr; exact mean_rpow_le P g h0 h1))

theorem mean_pow_renyi {a Λ : ℝ} (ha : 1 < a) {p p' : PMF γ} (hR : renyi a p p' ≤ .ofReal (Real.exp (a * Λ)))
    {f g : γ → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ b, f b ≤ c * g b ^ (1 - 1 / a)) :
    mean p f ≤ .ofReal (Real.exp Λ) * c * mean p' g ^ (1 - 1 / a) := by
  have a0 : 0 < a := by linarith
  have i1 : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  have i0 : 0 < a⁻¹ := inv_pos.2 a0
  have sub := support_subset_of_renyi ha (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hR)
  have H := holder (fun b => p b ^ a * p' b ^ (1 - a)) (fun b => p' b * g b) i0 i1
  rw [one_div] at h ⊢
  refine (mean_mono p fun b _ => h b).trans ?_
  rw [mean_mul, mul_comm _ c, mul_assoc]
  gcongr
  refine le_trans (ENNReal.tsum_le_tsum fun b => ?_) (H.trans ?_)
  · by_cases z : p b = 0
    · simp [z]
    rcases root_term ha (p b) (p'.apply_ne_top b) with e | ⟨e, -⟩
    · rw [ENNReal.mul_rpow_of_nonneg (p' b) (g b) (by linarith), ← mul_assoc]
      gcongr
    · exact absurd e (sub z)
  · gcongr
    · rw [← renyi_eq_sum]
      refine (ENNReal.rpow_le_rpow hR i0.le).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le i0.le, ← Real.exp_mul, mul_right_comm, mul_inv_cancel₀ a0.ne', one_mul]
    · exact le_of_eq rfl

theorem renyi_pi {ι : Type} [Fintype ι] {a : ℝ} (ha : 1 < a) (p p' : ι → PMF γ) :
    renyi a (Subgaussian.pi p) (Subgaussian.pi p') = ∏ i, renyi a (p i) (p' i) := by
  simp only [renyi_eq_sum, Subgaussian.pi_apply]
  rw [← Subgaussian.tsum_pi fun i b => p i b ^ a * p' i b ^ (1 - a)]
  refine tsum_congr fun y => ?_
  rw [prod_mul_distrib, ENNReal.prod_rpow_of_nonneg (by linarith),
    ENNReal.prod_rpow_of_ne_top fun i _ => (p' i).apply_ne_top _]

/-- Two hosts whose states are drawn from `μ i` and `ν i`. A call of the two marked kinds costs the factor `k` or `k'`, and the first
host may stop in a state from which nothing is won. -/
theorem run_power {I : Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (μ : I → PMF σ) (ν : I → PMF τ)
    {dead : σ → Prop} {o o' : Q → Bool} {k k' : ℝ≥0∞} (hk : 1 ≤ k) (hk' : 1 ≤ k') {β : ℝ} (h0 : 0 < β) (h1 : β ≤ 1)
    (stay : ∀ x s, dead s → ∀ r ∈ (h x s).support, dead r.2)
    (step : ∀ x i (F : R x × σ → ℝ≥0∞) (G : R x × τ → ℝ≥0∞) (c : ℝ≥0∞), (∀ r, dead r.2 → F r = 0) →
      (∀ a j, mean (μ j) (fun s => F (a, s)) ≤ c * mean (ν j) (fun t => G (a, t)) ^ β) →
      mean (μ i) (fun s => mean (h x s) F) ≤
        k ^ (o x).toNat * k' ^ (o' x).toNat * c * mean (ν i) (fun t => mean (h' x t) G) ^ β)
    {φ : α × σ → ℝ≥0∞} {φ' : α × τ → ℝ≥0∞} (zero : ∀ r, dead r.2 → φ r = 0)
    (last : ∀ a i, mean (μ i) (fun s => φ (a, s)) ≤ mean (ν i) (fun t => φ' (a, t)) ^ β)
    {p : Prog Q R α} {m m' : ℕ} (hp : Law.Calls o p m) (hp' : Law.Calls o' p m') (i : I) :
    mean (μ i) (fun s => mean (lawWith h p s) φ) ≤ k ^ m * k' ^ m' * mean (ν i) (fun t => mean (lawWith h' p t) φ') ^ β := by
  induction p generalizing i m m' with
  | ret a =>
    simp only [lawWith, mean_pure]
    exact (last a i).trans (le_mul_of_one_le_left' (one_le_mul (one_le_pow₀ hk) (one_le_pow₀ hk')))
  | draw l f ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm, mean_comm (ν i)]
    exact mean_pow l h0 h1 fun b hb => ih b (hp b hb) (hp' b hb) i
  | ask x f ih =>
    simp only [lawWith, mean_bind]
    refine (step x i (fun r => mean (lawWith h (f r.1) r.2) φ) (fun r => mean (lawWith h' (f r.1) r.2) φ') _ (fun r hr => ?_)
      fun a j => ih a (hp.2 a) (hp'.2 a) j).trans (le_of_eq ?_)
    · exact le_zero_iff.1 (mean_le _ fun u hu => (zero u (lawWith_inv stay _ hr u hu)).le)
    · rw [mul_mul_mul_comm, ← pow_add, ← pow_add, Nat.add_sub_cancel' hp.1, Nat.add_sub_cancel' hp'.1]

/-- An involution on pairs keeps the mean over two uniform draws. -/
theorem mean_swap {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (e : A × B → A × B) (he : Involutive e)
    (g : A × B → ℝ≥0∞) : mean (unif A) (fun a => mean (unif B) fun b => g (e (a, b))) =
      mean (unif A) fun a => mean (unif B) fun b => g (a, b) := by
  rw [← mean_unif_prod fun x => g (e x), ← mean_unif_prod]
  exact mean_unif_equiv he.toPerm g
end Pingo.Game.Masking
