import JointTest.Proof.Charged
import Common.Tools.Given
/-! # A simulation rule for `Under`

Each state of the first host is matched with a distribution on the states of the second, and with the factor that is left to spend. -/
noncomputable section
namespace JointTest.Proof.Loop
open Common Common.Ladder.Inter Function Classical Units
open scoped ENNReal
variable {Q σ σ' : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → σ' → PMF (R x × σ')}

theorem step_mix {ι : Type} (a : ι → ℝ≥0∞) (ν : ι → σ → ℝ≥0∞) (x : Q) (r : R x) (t : σ) :
    step h (fun t => ∑' i, a i * ν i t) x r t = ∑' i, a i * step h (ν i) x r t := by
  simp only [step, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm
theorem step_le {μ ν : σ → ℝ≥0∞} (l : ∀ t, μ t ≤ ν t) (x : Q) (r : R x) (t : σ) : step h μ x r t ≤ step h ν x r t :=
  ENNReal.tsum_le_tsum fun u => mul_le_mul_left (l u) _
theorem step_mul (κ : ℝ≥0∞) (μ : σ → ℝ≥0∞) (x : Q) (r : R x) (t : σ) :
    step h (fun t => κ * μ t) x r t = κ * step h μ x r t := by
  simp only [step, ← ENNReal.tsum_mul_left, mul_assoc]
/-- Bounds for pairs of weights give the bound for their mixtures. -/
theorem under_mix {ι : Type} {K κ K' : ℝ≥0∞} (a : ι → ℝ≥0∞) (b : K * κ ≤ K') (u : Prog Q R Unit) :
    ∀ {ν : ι → σ → ℝ≥0∞} {ν' : ι → σ' → ℝ≥0∞} {μ : σ → ℝ≥0∞} {μ' : σ' → ℝ≥0∞}, (∀ i, a i ≠ 0 → Under h h' K u (ν i) (ν' i)) →
      (∀ t, μ t ≤ ∑' i, a i * ν i t) → (∀ t, ∑' i, a i * ν' i t ≤ κ * μ' t) → Under h h' K' u μ μ' := by
  induction u with
  | ret _ =>
    intro ν ν' μ μ' e l l'
    calc ∑' t, μ t ≤ ∑' t, ∑' i, a i * ν i t := ENNReal.tsum_le_tsum l
      _ = ∑' i, a i * ∑' t, ν i t := by rw [ENNReal.tsum_comm]; simp only [ENNReal.tsum_mul_left]
      _ ≤ ∑' i, a i * (K * ∑' t, ν' i t) := ENNReal.tsum_le_tsum fun i => by
          by_cases c : a i = 0
          · simp [c]
          · exact mul_le_mul_right (e i c) _
      _ = K * ∑' t, ∑' i, a i * ν' i t := by
          rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]; simp only [ENNReal.tsum_mul_left, mul_left_comm]
      _ ≤ K * ∑' t, κ * μ' t := mul_le_mul_right (ENNReal.tsum_le_tsum l') _
      _ ≤ _ := by rw [ENNReal.tsum_mul_left, ← mul_assoc]; exact mul_le_mul_left b _
  | draw => intros; trivial
  | ask x k ih =>
    intro ν ν' μ μ' e l l' r
    refine ih r (fun i c => e i c r) (fun t => ?_) fun t => ?_
    · rw [← step_mix]; exact step_le l x r t
    · rw [← step_mix, ← step_mul]; exact step_le l' x r t
/-- **The rule.** A step of the first host, with the matched states drawn after it, is within a ratio of a step of the second. -/
theorem under_sim (Rel : σ → ℝ≥0∞ → PMF σ' → Prop) (one : ∀ s K P, Rel s K P → 1 ≤ K)
    (next : ∀ s K P x, Rel s K P → ∃ (B : Type) (p : PMF B) (f : B → R x × σ) (G : B → PMF σ') (κ K' : ℝ≥0∞),
      h x s = p.map f ∧ K' * κ ≤ K ∧ (∀ b ∈ p.support, Rel (f b).2 K' (G b)) ∧
      RatioLe κ (p.bind fun b => (G b).map ((f b).1, ·)) (P.bind (h' x)))
    (u : Prog Q R Unit) : ∀ s K P, Rel s K P → Under h h' K u (point s) P := by
  induction u with
  | ret _ =>
    intro s K P c
    have := tsum_point s fun _ => 1
    simp only [mul_one] at this
    show ∑' t, point s t ≤ K * ∑' t, P t
    rw [this, P.tsum_coe, mul_one]; exact one s K P c
  | draw => intros; trivial
  | ask x k ih =>
    intro s K P c r
    obtain ⟨B, p, f, G, κ, K', e, b, rel, ratio⟩ := next s K P x c
    refine under_mix (fun b => p b * ind ((f b).1 = r)) b (k r) (ν := fun b => point (f b).2) (ν' := fun b => G b)
      (fun b hb => ih r _ _ _ (rel b fun z => hb (by rw [z, zero_mul]))) (fun t => ?_) fun t => ?_
    · rw [step, tsum_point s fun u => h x u (r, t), e, PMF.map_apply]
      refine ENNReal.tsum_le_tsum fun b => ?_
      split_ifs with c
      · simp [← c, point]
      · exact zero_le
    · refine le_trans (ENNReal.tsum_le_tsum fun b => ?_) (ratio (r, t))
      rw [mul_assoc]
      refine mul_le_mul_right ?_ _
      by_cases c : (f b).1 = r
      · rw [ind_pos c, one_mul, PMF.map_apply]
        exact le_trans (by simp [c]) (ENNReal.le_tsum t)
      · simp [ind_neg c]
end JointTest.Proof.Loop
