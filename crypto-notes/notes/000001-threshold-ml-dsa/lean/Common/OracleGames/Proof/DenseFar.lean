import Common.OracleGames.Statement.Machine
/-! # A distance between laws

gap is the size of the difference of two numbers of ℝ≥0∞, and far sums it over the points of two laws. far bounds the
difference of chances of each event, and grows under bind by at most the distance of the kernels. -/
noncomputable section
namespace Common.Approx
open Classical
open scoped ENNReal
variable {β γ : Type}

def gap (a b : ℝ≥0∞) : ℝ≥0∞ := (a - b) + (b - a)
def far (μ ν : PMF γ) : ℝ≥0∞ := ∑' c, gap (μ c) (ν c)

theorem gap_self (a : ℝ≥0∞) : gap a a = 0 := by simp [gap]
theorem far_self (μ : PMF γ) : far μ μ = 0 := by simp [far, gap_self]
theorem sub_tsum_le (x y : β → ℝ≥0∞) : (∑' b, x b) - ∑' b, y b ≤ ∑' b, (x b - y b) := by
  rw [tsub_le_iff_right, ← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun b => le_tsub_add
theorem gap_tsum_le (x y : β → ℝ≥0∞) : gap (∑' b, x b) (∑' b, y b) ≤ ∑' b, gap (x b) (y b) := by
  unfold gap; rw [ENNReal.tsum_add]; exact add_le_add (sub_tsum_le x y) (sub_tsum_le y x)
theorem gap_mul_le (a b x y : ℝ≥0∞) : gap (a * x) (b * y) ≤ a * gap x y + gap a b * y := by
  have h1 : a * x - b * y ≤ a * (x - y) + (a - b) * y := by
    rw [tsub_le_iff_right]
    calc a * x ≤ a * ((x - y) + y) := by gcongr; exact le_tsub_add
      _ = a * (x - y) + a * y := mul_add ..
      _ ≤ a * (x - y) + ((a - b) + b) * y := by gcongr; exact le_tsub_add
      _ = _ := by rw [add_mul, add_assoc]
  have h2 : b * y - a * x ≤ a * (y - x) + (b - a) * y := by
    rw [tsub_le_iff_right]
    calc b * y ≤ ((b - a) + a) * y := by gcongr; exact le_tsub_add
      _ = (b - a) * y + a * y := add_mul ..
      _ ≤ (b - a) * y + a * ((y - x) + x) := by gcongr; exact le_tsub_add
      _ = _ := by rw [mul_add]; ring
  calc gap (a * x) (b * y) ≤ (a * (x - y) + (a - b) * y) + (a * (y - x) + (b - a) * y) := add_le_add h1 h2
    _ = _ := by unfold gap; ring
theorem far_bind (μ ν : PMF β) (f g : β → PMF γ) (δ : ℝ≥0∞) (h : ∀ b, far (f b) (g b) ≤ δ) :
    far (μ.bind f) (ν.bind g) ≤ δ + far μ ν := by
  calc far (μ.bind f) (ν.bind g) ≤ ∑' c, ∑' b, (μ b * gap (f b c) (g b c) + gap (μ b) (ν b) * g b c) :=
        ENNReal.tsum_le_tsum fun c => by
          rw [PMF.bind_apply, PMF.bind_apply]
          exact (gap_tsum_le _ _).trans (ENNReal.tsum_le_tsum fun b => gap_mul_le ..)
    _ = ∑' b, (μ b * far (f b) (g b) + gap (μ b) (ν b)) := by
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun b => ?_
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one, far]
    _ ≤ ∑' b, (μ b * δ + gap (μ b) (ν b)) := ENNReal.tsum_le_tsum fun b => by gcongr; exact h b
    _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, far]
theorem abs_le_of_gap {a b : ℝ≥0∞} {ε : ℝ} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hε : 0 ≤ ε) (h : gap a b ≤ .ofReal ε) :
    |a.toReal - b.toReal| ≤ ε := by
  have one {a b : ℝ≥0∞} (hb : b ≠ ⊤) (h : a - b ≤ .ofReal ε) : a.toReal - b.toReal ≤ ε := by
    rw [tsub_le_iff_right] at h
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hb⟩) h
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hb, ENNReal.toReal_ofReal hε] at this
    linarith
  have h1 := one hb (le_self_add.trans h)
  have h2 := one ha (le_add_self.trans h)
  rw [abs_le]; constructor <;> linarith
theorem event_ne_top (μ : PMF γ) (E : Set γ) : μ.toOuterMeasure E ≠ ⊤ := by
  rw [PMF.toOuterMeasure_apply]
  exact ne_top_of_le_ne_top (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
    (ENNReal.tsum_le_tsum fun c => Set.indicator_le_self E μ c)
theorem event_le (μ ν : PMF γ) (E : Set γ) {ε : ℝ} (hε : 0 ≤ ε) (h : far μ ν ≤ .ofReal ε) :
    |(μ.toOuterMeasure E).toReal - (ν.toOuterMeasure E).toReal| ≤ ε := by
  refine abs_le_of_gap (event_ne_top μ E) (event_ne_top ν E) hε (le_trans ?_ h)
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine (gap_tsum_le _ _).trans (ENNReal.tsum_le_tsum fun c => ?_)
  by_cases hc : c ∈ E <;> simp [hc, gap_self]
end Common.Approx
