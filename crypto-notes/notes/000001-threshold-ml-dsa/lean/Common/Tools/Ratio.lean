import Common.Tools.StatDistBind
/-! # Bounds on the ratio of masses

`RatioLe k p p'` is the Rényi divergence of order infinity. It multiplies along steps, and bounds each event by a factor. -/
noncomputable section
namespace Common
open Classical Finset Function
open scoped ENNReal
variable {β γ : Type} {k k' : ℝ≥0∞} {p p' p'' : PMF β}

theorem RatioLe.refl (p : PMF β) : RatioLe 1 p p := fun _ => (one_mul _).ge
theorem RatioLe.of_eq (h : p = p') (hk : 1 ≤ k) : RatioLe k p p' := fun _ => h ▸ le_mul_of_one_le_left' hk
theorem RatioLe.mono (h : RatioLe k p p') (l : k ≤ k') : RatioLe k' p p' := fun x => (h x).trans (mul_le_mul_left l _)
theorem RatioLe.trans (h : RatioLe k p p') (h' : RatioLe k' p' p'') : RatioLe (k * k') p p'' := fun x =>
  (h x).trans (by rw [mul_assoc]; exact mul_le_mul_right (h' x) _)
theorem RatioLe.mean_le (h : RatioLe k p p') (φ : β → ℝ≥0∞) : mean p φ ≤ k * mean p' φ :=
  mean_law_le h φ
theorem RatioLe.event_le (h : RatioLe k p p') (E : Set β) : p.toOuterMeasure E ≤ k * p'.toOuterMeasure E := by
  rw [← mean_ind_set, ← mean_ind_set]; exact h.mean_le _
theorem RatioLe.event_toReal_le {c : ℝ} (hc : 0 ≤ c) (h : RatioLe (.ofReal c) p p') (E : Set β) :
    (p.toOuterMeasure E).toReal ≤ c * (p'.toOuterMeasure E).toReal := by
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (event_ne_top p' E)) (h.event_le E)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at this
theorem RatioLe.apply_toReal_le {c : ℝ} (hc : 0 ≤ c) (h : RatioLe (.ofReal c) p p') (x : β) :
    (p x).toReal ≤ c * (p' x).toReal := by
  simpa only [PMF.toOuterMeasure_apply_singleton] using h.event_toReal_le hc {x}
theorem RatioLe.one_le (h : RatioLe k p p') : 1 ≤ k := by
  have := h.mean_le fun _ => 1
  rwa [mean_const, mean_const, mul_one] at this
theorem RatioLe.support_subset (h : RatioLe k p p') : p.support ⊆ p'.support := fun x hx z =>
  hx (nonpos_iff_eq_zero.1 ((h x).trans (by rw [z, mul_zero])))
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
theorem RatioLe.bind_right (p : PMF β) {f f' : β → PMF γ} (h : ∀ b ∈ p.support, RatioLe k (f b) (f' b)) :
    RatioLe k (p.bind f) (p.bind f') := by simpa using (RatioLe.refl p).bind h
theorem ratioLe_each : ∀ (n : ℕ) (p p' : Fin n → PMF β) (k : Fin n → ℝ≥0∞), (∀ i, RatioLe (k i) (p i) (p' i)) →
    RatioLe (∏ i, k i) (each n p) (each n p')
  | 0, _, _, _, _ => fun x => by simp [each]
  | n + 1, p, p', k, h => by
    rw [each_cons, each_cons, Fin.prod_univ_succ]
    exact (h 0).bind fun b _ => (ratioLe_each n _ _ _ fun i => h i.succ).map _
theorem ratioLe_each_pow (n : ℕ) {p p' : Fin n → PMF β} (h : ∀ i, RatioLe k (p i) (p' i)) :
    RatioLe (k ^ n) (each n p) (each n p') := by simpa using ratioLe_each n p p' (fun _ => k) h
theorem ratioLe_indep₂ {p1 p1' : Fin (5 * 256) → PMF ℤ} {p2 p2' : Fin (6 * 256) → PMF ℤ}
    (h1 : ∀ i, RatioLe k (p1 i) (p1' i)) (h2 : ∀ i, RatioLe k' (p2 i) (p2' i)) :
    RatioLe (k ^ 1280 * k' ^ 1536) (indep₂ p1 p2) (indep₂ p1' p2') :=
  (ratioLe_each_pow _ h1).bind fun _ _ => (ratioLe_each_pow _ h2).map _
theorem RatioLe.conv [Add β] {r r' : PMF β} (h : RatioLe k p p') (h' : RatioLe k' r r') :
    RatioLe (k * k') (conv p r) (conv p' r') := h.bind fun _ _ => h'.bind_left _
/-- A ratio of at most `k` gives a distance of at most `1 - 1/k`. -/
theorem RatioLe.excess_le (h : RatioLe k p p') : excess p p' ≤ 1 - k⁻¹ := by
  by_cases t : k = ⊤
  · simpa [t] using excess_le_one p p'
  have z : k ≠ 0 := (zero_lt_one.trans_le h.one_le).ne'
  have l : k⁻¹ ≤ ∑' x, min (p x) (p' x) := by
    rw [← mul_one k⁻¹, ← p.tsum_coe, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun x => le_min (mul_le_of_le_one_left' (ENNReal.inv_le_one.2 h.one_le)) ?_
    exact (mul_le_mul_right (h x) _).trans (by rw [← mul_assoc, ENNReal.inv_mul_cancel z t, one_mul])
  refine ENNReal.le_sub_of_add_le_right (ENNReal.inv_ne_top.2 z) ?_
  exact (add_le_add_right l _).trans (excess_add_min p p').le
theorem RatioLe.excess_le_sub (h : RatioLe (1 + k) p p') : excess p p' ≤ k := by
  rw [excess, ← mul_one k, ← p'.tsum_coe, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun x => tsub_le_iff_left.2 (by simpa [add_mul] using h x)
theorem RatioLe.statDist_le {ε : ℝ} (e : 0 ≤ ε) (h : RatioLe (.ofReal (1 + ε)) p p') : statDist p p' ≤ ε := by
  rw [ENNReal.ofReal_add zero_le_one e, ENNReal.ofReal_one] at h
  exact (statDist_le_iff e).2 h.excess_le_sub
/-- A ratio that holds outside a set: each event gains at most the mass of that set. -/
theorem mean_le_of_ratio_off (bad : Set β) (h : ∀ x, x ∉ bad → p x ≤ k * p' x) {φ : β → ℝ≥0∞} (hφ : ∀ b, φ b ≤ 1) :
    mean p φ ≤ k * mean p' φ + p.toOuterMeasure bad := by
  rw [PMF.toOuterMeasure_apply, mean, mean, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases c : x ∈ bad
  · exact le_add_left (by simpa [c] using mul_le_of_le_one_right' (hφ x))
  · exact le_add_right (by rw [← mul_assoc]; exact mul_le_mul_left (h x c) _)
end Common
