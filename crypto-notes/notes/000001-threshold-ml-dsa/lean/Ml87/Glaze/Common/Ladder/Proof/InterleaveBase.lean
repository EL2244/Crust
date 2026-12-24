import Ml87.Glaze.Common.Ladder.Proof.InterleaveSpec
import Ml87.Glaze.Common.Ladder.Proof.Law
-- A copy of `Common.Ladder.Proof.InterleaveBase`, cut to what is used here, with no constant changed.
/-! # Sums behind the theorem on interleaved sessions -/
noncomputable section
namespace Common.Ladder.Inter
open Classical Finset Function
open scoped ENNReal

/-- Hölder's inequality in the form that the induction uses. -/
theorem holder {β : Type*} {a : ℝ} (ha : 1 < a) {x k y : β → ℝ≥0∞} (h : ∀ b, x b ^ a ≤ k b * y b ^ (a - 1)) :
    (∑' b, x b) ^ a ≤ (∑' b, k b) * (∑' b, y b) ^ (a - 1) := by
  have a0 : 0 < a := by linarith
  have a1 : 0 < a - 1 := by linarith
  have hc : a.HolderConjugate (a / (a - 1)) := Real.HolderConjugate.conjExponent ha
  have one : ∀ b, x b ≤ k b ^ (1 / a) * y b ^ ((a - 1) / a) := fun b => by
    calc x b = (x b ^ a) ^ (1 / a) := by rw [← ENNReal.rpow_mul, mul_one_div_cancel a0.ne', ENNReal.rpow_one]
      _ ≤ (k b * y b ^ (a - 1)) ^ (1 / a) := by gcongr; exact h b
      _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div]
  have all : ∑' b, x b ≤ (∑' b, k b) ^ (1 / a) * (∑' b, y b) ^ ((a - 1) / a) := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun S => ?_
    calc ∑ b ∈ S, x b ≤ ∑ b ∈ S, k b ^ (1 / a) * y b ^ ((a - 1) / a) := sum_le_sum fun b _ => one b
      _ ≤ (∑ b ∈ S, (k b ^ (1 / a)) ^ a) ^ (1 / a) * (∑ b ∈ S, (y b ^ ((a - 1) / a)) ^ (a / (a - 1))) ^ (1 / (a / (a - 1))) :=
        ENNReal.inner_le_Lp_mul_Lq S _ _ hc
      _ = (∑ b ∈ S, k b) ^ (1 / a) * (∑ b ∈ S, y b) ^ ((a - 1) / a) := by
        have e1 : 1 / a * a = 1 := one_div_mul_cancel a0.ne'
        have e2 : (a - 1) / a * (a / (a - 1)) = 1 := by field_simp
        simp only [← ENNReal.rpow_mul, e1, e2, ENNReal.rpow_one, one_div_div]
      _ ≤ _ := by gcongr <;> exact ENNReal.sum_le_tsum S
  calc (∑' b, x b) ^ a ≤ ((∑' b, k b) ^ (1 / a) * (∑' b, y b) ^ ((a - 1) / a)) ^ a := by gcongr
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ a0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel a0.ne',
        ENNReal.rpow_one, div_mul_cancel₀ _ a0.ne']

theorem pow_le_of_div {a : ℝ} (ha : 1 < a) {x y v : ℝ≥0∞} (hy : y ≠ ⊤) (hv : v ≠ ⊤) (h : x ^ a / y ^ (a - 1) ≤ v) :
    x ^ a ≤ v * y ^ (a - 1) :=
  (ENNReal.div_le_iff_le_mul (.inr hv) (.inl (ENNReal.rpow_ne_top_of_nonneg (by linarith) hy))).1 h

/-- A sum of suprema is at most a bound on all sums of chosen values. -/
theorem tsum_iSup_le {β : Type*} {U : Type*} [Nonempty U] {f : β → U → ℝ≥0∞} {C : ℝ≥0∞}
    (h : ∀ g : β → U, ∑' b, f b (g b) ≤ C) : ∑' b, ⨆ u, f b u ≤ C := by
  have key : ∀ (S : Finset β) (c : ℝ≥0∞), (∀ g : β → U, c + ∑ b ∈ S, f b (g b) ≤ C) → c + ∑ b ∈ S, ⨆ u, f b u ≤ C := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro c hc; simpa using hc fun _ => Classical.arbitrary U
    | insert b S hb ih =>
      intro c hc
      rw [sum_insert hb, ← add_assoc, ENNReal.add_iSup, ENNReal.iSup_add]
      refine iSup_le fun u => ih _ fun g => ?_
      have := hc (update g b u)
      rw [sum_insert hb, update_self, ← add_assoc] at this
      refine le_of_eq_of_le ?_ this
      congr 1
      exact sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_of_not_mem hj hb)]
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  simpa using key S 0 fun g => by simpa using (ENNReal.sum_le_tsum S).trans (h g)

theorem tsum_map_mul {β γ : Type*} (p : PMF β) (f : β → γ) (φ : γ → ℝ≥0∞) :
    ∑' y, p.map f y * φ y = ∑' x, p x * φ (f x) := by
  simp only [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_eq_single (f x) fun y hy => by simp [hy]]
  simp

variable {ι : Type} [Fintype ι] {σ : ι → Type}
/-- A kernel that acts on one coordinate acts on that coordinate's weight. -/
theorem tsum_update (μ : (i : ι) → σ i → ℝ≥0∞) (i : ι) (K : σ i → σ i → ℝ≥0∞) (Φ : ((i : ι) → σ i) → ℝ≥0∞) :
    ∑' s : (j : ι) → σ j, (∏ j, μ j (s j)) * ∑' t, K (s i) t * Φ (update s i t) =
      ∑' s : (j : ι) → σ j, (∏ j, update μ i (fun t => ∑' u, μ i u * K u t) j (s j)) * Φ s := by
  let c : ((j : ι) → σ j) → ℝ≥0∞ := fun s => ∏ j ∈ univ.erase i, μ j (s j)
  have cu : ∀ s t, c (update s i t) = c s := fun s t =>
    prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
  have l : ∀ s : (j : ι) → σ j, ∏ j, μ j (s j) = μ i (s i) * c s := fun s => (mul_prod_erase _ _ (mem_univ i)).symm
  have r : ∀ (ν : σ i → ℝ≥0∞) (s : (j : ι) → σ j), ∏ j, update μ i ν j (s j) = ν (s i) * c s := fun ν s => by
    rw [← mul_prod_erase _ _ (mem_univ i), update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
  let τ : ((j : ι) → σ j) × σ i → ((j : ι) → σ j) × σ i := fun z => (update z.1 i z.2, z.1 i)
  have inv : Involutive τ := fun z => by simp [τ]
  simp only [l, r, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  rw [← ENNReal.tsum_prod, ← ENNReal.tsum_prod, ← inv.toPerm.tsum_eq]
  refine tsum_congr fun z => ?_
  simp only [Involutive.coe_toPerm, τ, update_self, cu, update_idem, update_eq_self]
  ring

/-- The weight of one state. -/
def point {τ : Type} (s : τ) : τ → ℝ≥0∞ := fun t => if t = s then 1 else 0
theorem tsum_point {τ : Type} (s : τ) (φ : τ → ℝ≥0∞) : ∑' t, point s t * φ t = φ s := by
  rw [tsum_eq_single s fun t ht => by simp [point, ht]]; simp [point]
theorem prod_point (s t : (i : ι) → σ i) : ∏ i, point (s i) (t i) = point s t := by
  by_cases h : t = s
  · subst h; simp [point]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [prod_eq_zero (mem_univ i) (by simp [point, hi])]; simp [point, h]
theorem tsum_prod_pi (s₀ : (i : ι) → σ i) (μ : (i : ι) → σ i → ℝ≥0∞) :
    ∑' s : (j : ι) → σ j, ∏ j, μ j (s j) = ∏ j, ∑' t, μ j t := by
  have key : ∀ S : Finset ι, ∑' s : (j : ι) → σ j, ∏ j, (if j ∈ S then μ j else point (s₀ j)) (s j) = ∏ j ∈ S, ∑' t, μ j t := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa [prod_point] using tsum_point s₀ fun _ => 1
    | insert i S hi ih =>
      have := tsum_update (fun j => if j ∈ S then μ j else point (s₀ j)) i (fun _ t => μ i t) fun _ => 1
      simp only [mul_one, if_neg hi, tsum_point] at this
      rw [ENNReal.tsum_mul_right] at this
      rw [prod_insert hi, ← ih, mul_comm, this]
      refine tsum_congr fun s => prod_congr rfl fun j _ => ?_
      by_cases e : j = i
      · subst e; simp
      · simp [e]
  simpa using key univ
end Common.Ladder.Inter
