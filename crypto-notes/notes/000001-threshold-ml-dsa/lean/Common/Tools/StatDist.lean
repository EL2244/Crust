import Common.Tools.Mean
/-! # Statistical distance

`statDist` is defined by events. Proofs go through `excess p p' = ∑ (p x - p' x)`, a sum of truncated differences in
`ℝ≥0∞`, which has the same value and composes without side conditions. -/
noncomputable section
namespace Common
open Classical Finset Function
open scoped ENNReal
variable {β γ : Type}

theorem mean_ind_set (p : PMF β) (E : Set β) : mean p (fun a => ind (a ∈ E)) = p.toOuterMeasure E := mean_ind p (· ∈ E)
theorem event_le_one (p : PMF β) (E : Set β) : p.toOuterMeasure E ≤ 1 := by
  rw [← mean_ind_set]; exact mean_ind_le_one p _
theorem event_ne_top (p : PMF β) (E : Set β) : p.toOuterMeasure E ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (event_le_one p E)
theorem event_compl (p : PMF β) (E : Set β) : p.toOuterMeasure E + p.toOuterMeasure Eᶜ = 1 := by
  rw [← mean_ind_set, ← mean_ind_set]; exact mean_ind_add_not p (· ∈ E)

/-- The mass by which `p` passes `p'`. It equals the statistical distance. -/
def excess (p p' : PMF β) : ℝ≥0∞ := ∑' x, (p x - p' x)

theorem excess_le_one (p p' : PMF β) : excess p p' ≤ 1 :=
  (ENNReal.tsum_le_tsum fun _ => tsub_le_self).trans p.tsum_coe.le
theorem excess_ne_top (p p' : PMF β) : excess p p' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (excess_le_one p p')
@[simp] theorem excess_self (p : PMF β) : excess p p = 0 := by simp [excess]
/-- The common mass and the excess add up to 1. -/
theorem excess_add_min (p p' : PMF β) : excess p p' + ∑' x, min (p x) (p' x) = 1 := by
  rw [excess, ← ENNReal.tsum_add, ← p.tsum_coe]
  exact tsum_congr fun x => tsub_add_min
theorem excess_comm (p p' : PMF β) : excess p p' = excess p' p := by
  have h := excess_add_min p p'; have h' := excess_add_min p' p
  simp only [min_comm (p' _)] at h'
  have t : ∑' x, min (p x) (p' x) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (h ▸ le_add_self)
  exact (ENNReal.add_left_inj t).1 (h.trans h'.symm)
theorem excess_triangle (p p' p'' : PMF β) : excess p p'' ≤ excess p p' + excess p' p'' := by
  rw [excess, excess, excess, ← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun x => tsub_le_tsub_add_tsub
/-- Means of functions into `[0, c]` differ by at most `c` times the distance. -/
theorem mean_le_add_excess_mul (p p' : PMF β) {φ : β → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ b, φ b ≤ c) :
    mean p φ ≤ mean p' φ + excess p p' * c := by
  rw [mean, mean, excess, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  calc p x * φ x ≤ (p' x + (p x - p' x)) * φ x := mul_le_mul_left le_add_tsub _
    _ ≤ _ := by rw [add_mul]; gcongr; exact h x
theorem mean_le_add_excess (p p' : PMF β) {φ : β → ℝ≥0∞} (h : ∀ b, φ b ≤ 1) : mean p φ ≤ mean p' φ + excess p p' := by
  simpa using mean_le_add_excess_mul p p' h
theorem event_le_add_excess (p p' : PMF β) (E : Set β) : p.toOuterMeasure E ≤ p'.toOuterMeasure E + excess p p' := by
  rw [← mean_ind_set, ← mean_ind_set]
  exact mean_le_add_excess p p' fun b => ind_le_one _
/-- The event on which `p` is the heavier attains the excess. -/
theorem event_eq_add_excess (p p' : PMF β) :
    p.toOuterMeasure {x | p' x < p x} = p'.toOuterMeasure {x | p' x < p x} + excess p p' := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, excess, ← ENNReal.tsum_add]
  refine tsum_congr fun x => ?_
  by_cases h : p' x < p x
  · simp [h, add_tsub_cancel_of_le h.le]
  · simp [h, tsub_eq_zero_of_le (not_lt.1 h)]
/-- A bound on all events bounds the excess. -/
theorem excess_le_of_events {p p' : PMF β} {δ : ℝ≥0∞} (h : ∀ E, p.toOuterMeasure E ≤ p'.toOuterMeasure E + δ) :
    excess p p' ≤ δ := by
  have := h {x | p' x < p x}
  rw [event_eq_add_excess] at this
  exact (ENNReal.add_le_add_iff_left (event_ne_top _ _)).1 this
/-- A bound on all means of functions into `[0, 1]` bounds the excess. -/
theorem excess_le_of_means {p p' : PMF β} {δ : ℝ≥0∞} (h : ∀ φ : β → ℝ≥0∞, (∀ b, φ b ≤ 1) → mean p φ ≤ mean p' φ + δ) :
    excess p p' ≤ δ := excess_le_of_events fun E => by
  rw [← mean_ind_set, ← mean_ind_set]
  exact h _ fun b => ind_le_one _

theorem abs_event_sub_le_excess (p p' : PMF β) (E : Set β) :
    |(p.toOuterMeasure E).toReal - (p'.toOuterMeasure E).toReal| ≤ (excess p p').toReal := by
  have key (p p' : PMF β) : (p.toOuterMeasure E).toReal ≤ (p'.toOuterMeasure E).toReal + (excess p p').toReal := by
    rw [← ENNReal.toReal_add (event_ne_top _ _) (excess_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨event_ne_top _ _, excess_ne_top _ _⟩) (event_le_add_excess p p' E)
  have a := key p p'; have b := key p' p
  rw [excess_comm p' p] at b
  rw [abs_le]; constructor <;> linarith
/-- The sum form of the statistical distance. -/
theorem statDist_eq_excess (p p' : PMF β) : statDist p p' = (excess p p').toReal := by
  refine le_antisymm (ciSup_le (abs_event_sub_le_excess p p')) ?_
  refine le_ciSup_of_le ⟨_, Set.forall_mem_range.2 (abs_event_sub_le_excess p p')⟩ {x | p' x < p x} ?_
  rw [event_eq_add_excess, ENNReal.toReal_add (event_ne_top _ _) (excess_ne_top _ _), add_sub_cancel_left,
    abs_of_nonneg ENNReal.toReal_nonneg]
theorem ofReal_statDist (p p' : PMF β) : ENNReal.ofReal (statDist p p') = excess p p' := by
  rw [statDist_eq_excess, ENNReal.ofReal_toReal (excess_ne_top _ _)]
theorem statDist_le_iff {p p' : PMF β} {ε : ℝ} (h : 0 ≤ ε) : statDist p p' ≤ ε ↔ excess p p' ≤ .ofReal ε := by
  rw [statDist_eq_excess, ENNReal.le_ofReal_iff_toReal_le (excess_ne_top _ _) h]
theorem statDist_le_toReal {p p' : PMF β} {δ : ℝ≥0∞} (t : δ ≠ ⊤) (h : excess p p' ≤ δ) : statDist p p' ≤ δ.toReal := by
  rw [statDist_eq_excess]; exact ENNReal.toReal_mono t h
theorem excess_le_ofReal {p p' : PMF β} {ε : ℝ} (h : statDist p p' ≤ ε) : excess p p' ≤ .ofReal ε := by
  rw [← ofReal_statDist]; exact ENNReal.ofReal_le_ofReal h
theorem statDist_nonneg (p p' : PMF β) : 0 ≤ statDist p p' := by rw [statDist_eq_excess]; exact ENNReal.toReal_nonneg
theorem statDist_le_one (p p' : PMF β) : statDist p p' ≤ 1 := by
  simpa using statDist_le_toReal ENNReal.one_ne_top (excess_le_one p p')
@[simp] theorem statDist_self (p : PMF β) : statDist p p = 0 := by simp [statDist_eq_excess]
theorem statDist_comm (p p' : PMF β) : statDist p p' = statDist p' p := by
  rw [statDist_eq_excess, statDist_eq_excess, excess_comm]
theorem statDist_triangle (p p' p'' : PMF β) : statDist p p'' ≤ statDist p p' + statDist p' p'' := by
  rw [statDist_eq_excess p p', statDist_eq_excess p', ← ENNReal.toReal_add (excess_ne_top _ _) (excess_ne_top _ _)]
  exact statDist_le_toReal (ENNReal.add_ne_top.2 ⟨excess_ne_top _ _, excess_ne_top _ _⟩) (excess_triangle ..)
theorem statDist_eq_zero {p p' : PMF β} : statDist p p' = 0 ↔ p = p' := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  have z (p p' : PMF β) (h : statDist p p' = 0) (x) : p x ≤ p' x := by
    have : excess p p' = 0 := by rw [← ofReal_statDist, h, ENNReal.ofReal_zero]
    exact tsub_eq_zero_iff_le.1 (ENNReal.tsum_eq_zero.1 this x)
  exact PMF.ext fun x => le_antisymm (z p p' h x) (z p' p (statDist_comm p p' ▸ h) x)
/-- No event tells two distributions apart by more than their distance. -/
theorem abs_event_sub_le (p p' : PMF β) (E : Set β) :
    |(p.toOuterMeasure E).toReal - (p'.toOuterMeasure E).toReal| ≤ statDist p p' :=
  statDist_eq_excess p p' ▸ abs_event_sub_le_excess p p' E
theorem event_le_add_statDist (p p' : PMF β) (E : Set β) :
    (p.toOuterMeasure E).toReal ≤ (p'.toOuterMeasure E).toReal + statDist p p' := by
  have := (abs_le.1 (abs_event_sub_le p p' E)).2; linarith
theorem abs_apply_sub_le (p p' : PMF β) (x : β) : |(p x).toReal - (p' x).toReal| ≤ statDist p p' := by
  simpa only [PMF.toOuterMeasure_apply_singleton] using abs_event_sub_le p p' {x}
theorem abs_mean_sub_le (p p' : PMF β) {φ : β → ℝ≥0∞} (h : ∀ b, φ b ≤ 1) :
    |(mean p φ).toReal - (mean p' φ).toReal| ≤ statDist p p' := by
  have key (p p' : PMF β) : (mean p φ).toReal ≤ (mean p' φ).toReal + statDist p p' := by
    have t := ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one p' h)
    rw [statDist_eq_excess, ← ENNReal.toReal_add t (excess_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨t, excess_ne_top _ _⟩) (mean_le_add_excess p p' h)
  have a := key p p'; have b := key p' p
  rw [statDist_comm p' p] at b
  rw [abs_le]; constructor <;> linarith
theorem statDist_le_of_events {p p' : PMF β} {ε : ℝ}
    (h : ∀ E, (p.toOuterMeasure E).toReal ≤ (p'.toOuterMeasure E).toReal + ε) : statDist p p' ≤ ε := by
  have := h {x | p' x < p x}
  rw [event_eq_add_excess, ENNReal.toReal_add (event_ne_top _ _) (excess_ne_top _ _)] at this
  rw [statDist_eq_excess]; linarith
/-- Twice the distance is the sum of the absolute differences of masses. -/
theorem two_mul_excess (p p' : PMF β) : 2 * excess p p' = ∑' x, (p x - p' x + (p' x - p x)) := by
  rw [ENNReal.tsum_add, two_mul]; congr 1; exact excess_comm p p'
theorem statDist_eq_half_sum [Fintype β] (p p' : PMF β) :
    statDist p p' = (∑ x, |(p x).toReal - (p' x).toReal|) / 2 := by
  have h := congrArg ENNReal.toReal (two_mul_excess p p')
  have f (x) : p x - p' x + (p' x - p x) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.sub_ne_top (p.apply_ne_top x), ENNReal.sub_ne_top (p'.apply_ne_top x)⟩
  rw [tsum_fintype, ENNReal.toReal_sum fun x _ => f x, ENNReal.toReal_mul] at h
  rw [statDist_eq_excess, eq_div_iff two_ne_zero, mul_comm, ← show (2 : ℝ≥0∞).toReal = 2 by simp, h]
  refine sum_congr rfl fun x _ => ?_
  rcases le_total (p x) (p' x) with l | l
  · rw [tsub_eq_zero_of_le l, zero_add, ENNReal.toReal_sub_of_le l (p'.apply_ne_top x), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (ENNReal.toReal_mono (p'.apply_ne_top x) l))]
  · rw [tsub_eq_zero_of_le l, add_zero, ENNReal.toReal_sub_of_le l (p.apply_ne_top x),
      abs_of_nonneg (sub_nonneg.2 (ENNReal.toReal_mono (p.apply_ne_top x) l))]
end Common
