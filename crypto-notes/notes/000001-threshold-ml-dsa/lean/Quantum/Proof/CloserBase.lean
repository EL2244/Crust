import Quantum.Statement.Closer
import Quantum.Proof.BaseLaw
/-! # Nearby: tools

A bound on the chance of every event bounds the mean of every test with values in [0, 1], by the event where one law
exceeds the other. So Nearby passes through bind on either side, serve, map, aside and a wrap's run. -/
noncomputable section
namespace Quantum
open Classical Common
open scoped ENNReal
variable {Q Q' α β γ σ τ : Type} {R : Q → Type} {R' : Q' → Type}

namespace Nearby
theorem ev_le_one (μ : PMF γ) (E : Set γ) : μ.toOuterMeasure E ≤ 1 := by
  rw [PMF.toOuterMeasure_apply]
  exact (ENNReal.tsum_le_tsum fun x => Set.indicator_le_self E μ x).trans (le_of_eq μ.tsum_coe)
theorem ev_ne_top (μ : PMF γ) (E : Set γ) : μ.toOuterMeasure E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (ev_le_one μ E)
/-- Subtraction of sums, on any type. -/
theorem tsum_tsub {f g : γ → ℝ≥0∞} (hg : ∑' x, g x ≠ ⊤) (h : ∀ x, g x ≤ f x) :
    ∑' x, (f x - g x) = ∑' x, f x - ∑' x, g x := by
  refine ENNReal.eq_sub_of_add_eq hg ?_
  rw [← ENNReal.tsum_add]; exact tsum_congr fun x => tsub_add_cancel_of_le (h x)
/-- Two laws whose events differ by at most c. -/
def Ev (c : ℝ≥0∞) (μ ν : PMF γ) : Prop := ∀ E : Set γ, μ.toOuterMeasure E ≤ ν.toOuterMeasure E + c

theorem tsub_sum (μ ν : PMF γ) : ∑' x, (μ x - ν x) = μ.toOuterMeasure {x | ν x < μ x} - ν.toOuterMeasure {x | ν x < μ x} := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← tsum_tsub]
  · refine tsum_congr fun x => ?_
    by_cases hx : ν x < μ x
    · simp [Set.indicator, hx]
    · simp only [Set.indicator, Set.mem_ofPred_eq, hx, if_false, tsub_self]
      exact tsub_eq_zero_of_le (not_lt.1 hx)
  · rw [← PMF.toOuterMeasure_apply]; exact ev_ne_top ν _
  · intro x
    by_cases hx : ν x < μ x
    · simp [Set.indicator, hx, hx.le]
    · simp [Set.indicator, hx]

/-- A test with values in [0, 1] has its mean within c. -/
theorem mean_le {c : ℝ≥0∞} {μ ν : PMF γ} (h : Ev c μ ν) (g : γ → ℝ≥0∞) (hg : ∀ x, g x ≤ 1) :
    ∑' x, μ x * g x ≤ ∑' x, ν x * g x + c := by
  have step : ∀ x, μ x * g x ≤ ν x * g x + (μ x - ν x) := fun x => by
    calc μ x * g x ≤ (ν x + (μ x - ν x)) * g x := by gcongr; exact le_add_tsub
      _ = ν x * g x + (μ x - ν x) * g x := add_mul ..
      _ ≤ ν x * g x + (μ x - ν x) := by gcongr; exact mul_le_of_le_one_right' (hg x)
  calc ∑' x, μ x * g x ≤ ∑' x, (ν x * g x + (μ x - ν x)) := ENNReal.tsum_le_tsum step
    _ = ∑' x, ν x * g x + ∑' x, (μ x - ν x) := ENNReal.tsum_add
    _ ≤ ∑' x, ν x * g x + c := by
      gcongr
      rw [tsub_sum]
      exact tsub_le_iff_right.2 ((h _).trans (le_of_eq (add_comm _ _)))

/-- Events after a bind on the left. -/
theorem bind_left {c : ℝ≥0∞} {μ ν : PMF γ} (h : Ev c μ ν) (K : γ → PMF β) : Ev c (μ.bind K) (ν.bind K) := fun E => by
  simp only [PMF.toOuterMeasure_bind_apply]
  exact mean_le h _ fun x => ev_le_one (K x) E

/-- Events after a bind on the right, with a bound for each branch. -/
theorem bind_right {c : ℝ≥0∞} (μ : PMF γ) {K K' : γ → PMF β} (h : ∀ x, Ev c (K x) (K' x)) : Ev c (μ.bind K) (μ.bind K') :=
  fun E => by
  simp only [PMF.toOuterMeasure_bind_apply]
  calc ∑' x, μ x * (K x).toOuterMeasure E ≤ ∑' x, μ x * ((K' x).toOuterMeasure E + c) :=
        ENNReal.tsum_le_tsum fun x => by gcongr; exact h x E
    _ = ∑' x, μ x * (K' x).toOuterMeasure E + c := by
      simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

theorem map {c : ℝ≥0∞} {μ ν : PMF γ} (h : Ev c μ ν) (f : γ → β) : Ev c (μ.map f) (ν.map f) := fun E => by
  simp only [PMF.toOuterMeasure_map_apply]; exact h _

/-- The real form of Nearby at one host, in both directions. -/
theorem ev_of_abs {η : ℝ} {μ ν : PMF γ} (h : ∀ E : Set γ, |(μ.toOuterMeasure E).toReal - (ν.toOuterMeasure E).toReal| ≤ η) :
    Ev (.ofReal η) μ ν := fun E => by
  have hμ := ev_le_one μ E; have hν := ev_le_one ν E
  have a := (abs_le.1 (h E)).2
  rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hμ),
    ← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hν), ← ENNReal.ofReal_add ENNReal.toReal_nonneg
      (le_trans (abs_nonneg _) (h ∅))]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem abs_of_ev {η : ℝ} (hη : 0 ≤ η) {μ ν : PMF γ} (h : Ev (.ofReal η) μ ν) (h' : Ev (.ofReal η) ν μ) (E : Set γ) :
    |(μ.toOuterMeasure E).toReal - (ν.toOuterMeasure E).toReal| ≤ η := by
  have fin (ρ : PMF γ) : ρ.toOuterMeasure E ≠ ⊤ := ev_ne_top ρ E
  have a := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin ν, ENNReal.ofReal_ne_top⟩) (h E)
  have b := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin μ, ENNReal.ofReal_ne_top⟩) (h' E)
  rw [ENNReal.toReal_add (fin ν) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hη] at a
  rw [ENNReal.toReal_add (fin μ) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hη] at b
  exact abs_le.2 ⟨by linarith, by linarith⟩
end Nearby
end Quantum
