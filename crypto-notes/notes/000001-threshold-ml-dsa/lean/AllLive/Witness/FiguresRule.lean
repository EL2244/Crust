import AllLive.Statement.Rule
import MomentMatching.Proof.MaskedSum
/-! # The table of a row as a rule, with envelopes that open near the edges alone -/
noncomputable section
namespace AllLive.Witness
open Classical Finset MeasureTheory ProbabilityTheory MomentMatching
open scoped ENNReal
variable (r : Row)

/-- Edge `j` of the cells. -/
def edge (j : ℕ) : ℝ := (j : ℝ) / r.m - 10
/-- The number of edges that `θ` reaches. -/
def idx (θ : ℝ) : ℕ := card ((range (20 * r.m + 1)).filter fun j : ℕ => edge r j ≤ θ)
/-- Entry `n` of the table, as a chance. -/
def entry (n : ℕ) : ℝ := min 1 ((r.tab.getD n 0 : ℕ) / 2 ^ 63)
theorem W_idx (θ : ℝ) : r.W θ = entry r (idx r θ) := rfl
theorem entry_mem (n : ℕ) : 0 ≤ entry r n ∧ entry r n ≤ 1 := ⟨le_min zero_le_one (by positivity), min_le_left ..⟩
theorem idx_le (θ : ℝ) : idx r θ ≤ 20 * r.m + 1 := (card_filter_le ..).trans_eq (card_range _)
theorem edge_mono : Monotone (edge r) := fun a b h => by
  unfold edge; gcongr
theorem edge_succ (j : ℕ) : edge r (j + 1) = edge r j + 1 / r.m := by unfold edge; push_cast; ring
variable {r}
theorem le_iff_lt_idx {θ : ℝ} {j : ℕ} (hj : j ≤ 20 * r.m) : edge r j ≤ θ ↔ j < idx r θ := by
  constructor
  · intro h
    have : range (j + 1) ⊆ (range (20 * r.m + 1)).filter fun j : ℕ => edge r j ≤ θ := fun i hi =>
      mem_filter.2 ⟨mem_range.2 (by have := mem_range.1 hi; omega), (edge_mono r (Nat.lt_succ_iff.1 (mem_range.1 hi))).trans h⟩
    have := card_le_card this
    rwa [card_range] at this
  · intro h; by_contra n
    have : ((range (20 * r.m + 1)).filter fun j : ℕ => edge r j ≤ θ) ⊆ range j := fun i hi =>
      mem_range.2 (lt_of_not_ge fun l => n ((edge_mono r l).trans (mem_filter.1 hi).2))
    have := card_le_card this
    rw [card_range] at this; exact absurd h (not_lt.2 this)
theorem idx_mono : Monotone (idx r) := fun _ _ h =>
  card_le_card fun _ hi => mem_filter.2 ⟨(mem_filter.1 hi).1, (mem_filter.1 hi).2.trans h⟩
theorem measurable_W : Measurable r.W := (measurable_of_countable (entry r)).comp idx_mono.measurable
theorem W_mem (θ : ℝ) : 0 ≤ r.W θ ∧ r.W θ ≤ 1 := entry_mem r _
/-- A window shorter than a cell holds one edge at most. -/
theorem idx_window {a b : ℝ} (h : b - a < 1 / r.m) : idx r b ≤ idx r a + 1 := by
  by_contra n
  have l := idx_le r b
  have h1 : edge r (idx r a + 1) ≤ b := (le_iff_lt_idx (by omega)).2 (by omega)
  have h2 : ¬ edge r (idx r a) ≤ a := fun c => lt_irrefl _ ((le_iff_lt_idx (by omega)).1 c)
  rw [edge_succ] at h1; linarith [not_le.1 h2]
variable (r)
def rule : Rule := ⟨r.W, measurable_W, W_mem⟩
theorem εθ_pos : 0 < εθ := by unfold εθ; positivity
/-- The larger and the smaller of the values at the two ends of the window. -/
def env (hm : 2 * εθ < 1 / r.m) : Env (rule r).ψ εθ where
  ψp x := max (r.W (x - εθ)) (r.W (x + εθ))
  ψm x := min (r.W (x - εθ)) (r.W (x + εθ))
  mp := (measurable_W.comp (by fun_prop)).max (measurable_W.comp (by fun_prop))
  mm := (measurable_W.comp (by fun_prop)).min (measurable_W.comp (by fun_prop))
  le x y h := by
    obtain ⟨h1, h2⟩ := abs_le.1 h
    have a : idx r (x - εθ) ≤ idx r y := idx_mono (by linarith)
    have b : idx r y ≤ idx r (x + εθ) := idx_mono (by linarith)
    have c : idx r (x + εθ) ≤ idx r (x - εθ) + 1 := idx_window (by linarith)
    show min _ _ ≤ r.W y ∧ r.W y ≤ max _ _
    simp only [W_idx]
    rcases (by omega : idx r y = idx r (x - εθ) ∨ idx r y = idx r (x + εθ)) with e | e <;> rw [e]
    exacts [⟨min_le_left .., le_max_left ..⟩, ⟨min_le_right .., le_max_right ..⟩]
  bd x := ⟨le_min (W_mem _).1 (W_mem _).1, max_le (W_mem _).2 (W_mem _).2⟩
variable {r} {hm : 2 * εθ < 1 / r.m}
theorem env_p_mem (x : ℝ) : 0 ≤ (env r hm).ψp x ∧ (env r hm).ψp x ≤ 1 :=
  ⟨le_max_of_le_left (W_mem _).1, ((env r hm).bd x).2⟩
theorem env_m_mem (x : ℝ) : 0 ≤ (env r hm).ψm x ∧ (env r hm).ψm x ≤ 1 :=
  ⟨((env r hm).bd x).1, min_le_of_left_le (W_mem _).2⟩
theorem env_m_le_p (x : ℝ) : (env r hm).ψm x ≤ (env r hm).ψp x := min_le_max
/-- The window around edge `j`. -/
def window (r : Row) (j : ℕ) : Set ℝ := Set.Ico (edge r j - εθ) (edge r j + εθ)
/-- The jump of the table at edge `j`. -/
def jump (r : Row) (j : ℕ) : ℝ := entry r (j + 1) - entry r j
/-- The envelopes differ by the jump at an edge inside its window, and nowhere else. -/
theorem env_gap (x : ℝ) : (env r hm).ψp x - (env r hm).ψm x ≤
    ∑ j ∈ range (20 * r.m + 1), (window r j).indicator (fun _ => |jump r j|) x := by
  have nn : ∀ j ∈ range (20 * r.m + 1), 0 ≤ (window r j).indicator (fun _ => |jump r j|) x :=
    fun _ _ => Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
  show max _ _ - min _ _ ≤ _
  rw [max_sub_min_eq_abs', W_idx, W_idx]
  have a : idx r (x - εθ) ≤ idx r (x + εθ) := idx_mono (by linarith [εθ_pos])
  have c : idx r (x + εθ) ≤ idx r (x - εθ) + 1 := idx_window (by linarith)
  have l := idx_le r (x + εθ)
  rcases (by omega : idx r (x + εθ) = idx r (x - εθ) ∨ idx r (x + εθ) = idx r (x - εθ) + 1) with e | e
  · rw [e, sub_self, abs_zero]; exact sum_nonneg nn
  · refine le_trans (le_of_eq ?_) (single_le_sum nn (mem_range.2 (show idx r (x - εθ) < _ by omega)))
    have h1 : edge r (idx r (x - εθ)) ≤ x + εθ := (le_iff_lt_idx (by omega)).2 (by omega)
    have h2 : ¬ edge r (idx r (x - εθ)) ≤ x - εθ := fun c => lt_irrefl _ ((le_iff_lt_idx (by omega)).1 c)
    rw [Set.indicator_of_mem (show x ∈ window r _ from ⟨by linarith, by linarith [not_le.1 h2]⟩), e, jump, abs_sub_comm]
theorem abs_jump_le (j : ℕ) : |jump r j| ≤ 1 := by
  have := entry_mem r j; have := entry_mem r (j + 1); unfold jump; rw [abs_le]; constructor <;> linarith
/-- Above the last edge the table refuses. -/
theorem W_top (h0 : r.tab.getD (20 * r.m + 1) 0 = 0) (hp : 0 < r.m) {θ : ℝ} (h : 10 ≤ θ) : r.W θ = 0 := by
  have e : edge r (20 * r.m) = 10 := by
    have : (r.m : ℝ) ≠ 0 := by positivity
    unfold edge; push_cast; field_simp; norm_num
  have : idx r θ = 20 * r.m + 1 := le_antisymm (idx_le r θ) ((le_iff_lt_idx le_rfl).1 (e ▸ h))
  rw [W_idx, this, entry, h0]; simp

/-! ## Small facts on the normal distribution -/
theorem pdf_le (x : ℝ) : gaussianPDFReal 0 1 x ≤ 0.4 * Real.exp (-x ^ 2 / 2) := by
  have : (2.5 : ℝ) ≤ √(2 * Real.pi) := Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_d2])
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  refine mul_le_mul_of_nonneg_right ((inv_anti₀ (by norm_num) this).trans (by norm_num)) (Real.exp_pos _).le
/-- The mass of an interval on which `|x| ≥ c`. -/
theorem γ1_Ico_le {a b c : ℝ} (hc : 0 ≤ c) (h : ∀ x ∈ Set.Ico a b, c ≤ |x|) :
    γ1 (Set.Ico a b) ≤ .ofReal (0.4 * Real.exp (-c ^ 2 / 2) * (b - a)) := by
  rw [gaussianReal_apply 0 one_ne_zero, ENNReal.ofReal_mul (by positivity), ← Real.volume_Ico, ← setLIntegral_const]
  refine setLIntegral_mono' measurableSet_Ico fun x hx => ENNReal.ofReal_le_ofReal ((pdf_le x).trans ?_)
  have : c ^ 2 ≤ x ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ hc (h x hx) 2
  gcongr
end AllLive.Witness
