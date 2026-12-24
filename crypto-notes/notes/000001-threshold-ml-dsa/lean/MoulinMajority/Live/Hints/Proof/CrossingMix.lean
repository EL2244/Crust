import MoulinMajority.Live.Hints.Proof.CosetsMixed
import MoulinMajority.Live.Hints.Proof.Smooth
/-! # A tail of the normal density lies under a mixture of narrow ones -/
noncomputable section
namespace MoulinMajority.Live.Hints
open Common Finset Classical Real
open scoped ENNReal

/-- A bound on the mass at one centre of the grid with the step 1023/32. -/
def piece (t : ℝ) : ℝ≥0∞ := .ofReal (1023 / 32 / 43300 * exp (-t ^ 2 / (2 * 17279 ^ 2)))
theorem Mixed.neg {σ : ℝ} {ω : ℤ → ℝ≥0∞} {M : ℝ≥0∞} (h : Mixed σ ω M) : Mixed σ (fun z => ω (-z)) M := by
  obtain ⟨a, s, μ, w, c, d⟩ := h
  refine ⟨a, s, fun j => -μ j, w, c, fun z => (d (-z)).trans_eq (tsum_congr fun j => ?_)⟩
  rw [← bell_neg]; congr 2; push_cast; ring
theorem summable_half {u : ℝ} (u0 : 0 < u) (c : ℝ) : Summable fun j : ℕ => exp (-((j : ℝ) - c) ^ 2 / (2 * u)) := by
  simpa [Function.comp_def] using (Smoothing.summable_theta u0 c).comp_injective (i := fun j : ℕ => (j : ℤ)) Nat.cast_injective
theorem half_sum {u c : ℝ} (hu : 10 ≤ u) (h : √(2 * π * u) ≤ 12.95) (hc : 0 ≤ c) :
    √(2 * π * u) * (1 - 1 / 43301) ≤ ∑' j : ℕ, exp (-((j : ℝ) - c) ^ 2 / (2 * u)) + 6 * exp (-c ^ 2 / (2 * u)) := by
  have u0 : 0 < u := by linarith
  have e : Smoothing.eps u ≤ 1 / 43301 := (Smoothing.eps_le_of_ten_le hu).trans
    (one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (pow_le_pow_right₀ one_le_two (show 16 ≤ 280 by norm_num))))
  have s1 := summable_half u0
  have s2 (c : ℝ) : Summable fun j : ℕ => exp (-((j : ℝ) + 1 + c) ^ 2 / (2 * u)) :=
    ((summable_nat_add_iff 1).2 (s1 (-c))).congr fun j => by push_cast; ring_nf
  have split (c : ℝ) : Smoothing.theta u c = ∑' j : ℕ, exp (-((j : ℝ) - c) ^ 2 / (2 * u)) + ∑' j : ℕ, exp (-((j : ℝ) + 1 + c) ^ 2 / (2 * u)) := by
    rw [Smoothing.theta, tsum_of_nat_of_neg_add_one (f := fun n : ℤ => exp (-((n : ℝ) - c) ^ 2 / (2 * u))) (by simpa using s1 c)
      ((s2 c).congr fun j => by push_cast; ring_nf)]
    congr 1
    exact tsum_congr fun j => by push_cast; ring_nf
  have six : ∑' j : ℕ, exp (-((j : ℝ) + 1 + 0) ^ 2 / (2 * u)) ≤ 6 := by
    have a := split 0
    have b := Smoothing.theta_le u0 0
    rw [(s1 0).tsum_eq_zero_add] at a
    have c : ∑' j : ℕ, exp (-(((j + 1 : ℕ) : ℝ) - 0) ^ 2 / (2 * u)) = ∑' j : ℕ, exp (-((j : ℝ) + 1 + 0) ^ 2 / (2 * u)) :=
      tsum_congr fun j => by push_cast; ring_nf
    rw [c] at a
    simp only [Nat.cast_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div, exp_zero] at a
    nlinarith [Real.sqrt_nonneg (2 * π * u), Smoothing.eps_nonneg u]
  have low : ∑' j : ℕ, exp (-((j : ℝ) + 1 + c) ^ 2 / (2 * u)) ≤ 6 * exp (-c ^ 2 / (2 * u)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right six (exp_pos _).le)
    rw [← tsum_mul_right]
    refine (s2 c).tsum_le_tsum (fun j => ?_) ((s2 0).mul_right _)
    rw [← exp_add, ← add_div]
    gcongr
    nlinarith [mul_nonneg hc (Nat.cast_nonneg (α := ℝ) j)]
  have l := Smoothing.le_theta u0 c
  rw [split] at l
  nlinarith [Real.sqrt_nonneg (2 * π * u)]
theorem piece_bell {s x μ : ℝ} (h1 : 17278 ≤ s) (h2 : s ≤ 17279) :
    .ofReal (1023 / 32 / 43300 / (165 * √(2 * π)) * exp (-x ^ 2 / (2 * s ^ 2)) *
      exp (-(μ - (s ^ 2 - 165 ^ 2) / s ^ 2 * x) ^ 2 / (2 * (165 ^ 2 * (s ^ 2 - 165 ^ 2) / s ^ 2)))) ≤ piece μ * bell 165 (x - μ) := by
  have v : 0 < s ^ 2 - 165 ^ 2 := by nlinarith
  have s0 : 0 < s := by linarith
  rw [piece, bell, ← ENNReal.ofReal_mul (by positivity), Smoothing.density]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : -x ^ 2 / (2 * s ^ 2) + -(μ - (s ^ 2 - 165 ^ 2) / s ^ 2 * x) ^ 2 / (2 * (165 ^ 2 * (s ^ 2 - 165 ^ 2) / s ^ 2)) =
      -μ ^ 2 / (2 * (s ^ 2 - 165 ^ 2)) + -(x - μ) ^ 2 / (2 * 165 ^ 2) := by
    field_simp; ring
  have m : -μ ^ 2 / (2 * (s ^ 2 - 165 ^ 2)) ≤ -μ ^ 2 / (2 * 17279 ^ 2) := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
  rw [mul_assoc, ← exp_add, e, exp_add]
  refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.2 m) (by norm_num)) (by positivity))
theorem narrow_facts {r : ℝ} (r1 : r ≤ 1) (r2 : 1 - 8 / 87700 ≤ r) :
    10 ≤ 165 ^ 2 * r / (1023 / 32) ^ 2 ∧ √(2 * π * (165 ^ 2 * r / (1023 / 32) ^ 2)) ≤ 12.95 := by
  have p2 := Real.pi_lt_d6
  refine ⟨by rw [le_div_iff₀ (by norm_num)]; linarith, Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩⟩
  calc 2 * π * (165 ^ 2 * r / (1023 / 32) ^ 2) ≤ 2 * 3.141593 * (165 ^ 2 * 1 / (1023 / 32) ^ 2) := by
        have : 0 ≤ r := by linarith
        gcongr
    _ ≤ _ := by norm_num
theorem root_le {s : ℝ} (s0 : 0 < s) (v : 298502059 ≤ s ^ 2 - 165 ^ 2) :
    43301 * 165 / (1023 / 32 * s) ≤ √(2 * π * (165 ^ 2 * (s ^ 2 - 165 ^ 2) / s ^ 2 / (1023 / 32) ^ 2)) := by
  have p1 := Real.pi_gt_d6
  refine Real.le_sqrt_of_sq_le ?_
  generalize s ^ 2 - 165 ^ 2 = V at v ⊢
  calc (43301 * 165 / (1023 / 32 * s)) ^ 2 = 43301 ^ 2 * (165 ^ 2 / s ^ 2 / (1023 / 32) ^ 2) := by field_simp
    _ ≤ (2 * π * V) * (165 ^ 2 / s ^ 2 / (1023 / 32) ^ 2) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := by ring
/-- The centres are κ + y + 1023 j/32 for j ≥ 0, and the first one carries six pieces more. -/
theorem mixTail (κ y : ℝ) (hy : y ≤ 87600) :
    Mixed 165 (fun z => bell s₂ (z - κ) * ind (y + 8 ≤ z - κ)) (∑' j : ℕ, piece (y + 1023 / 32 * j) + 6 * piece y) := by
  obtain ⟨h1, h2⟩ := s₂_bounds
  refine Mixed.add (ω := fun z => ∑' j : ℕ, piece (y + 1023 / 32 * j) * bell 165 (z - (κ + (y + 1023 / 32 * j))))
    (.of_index _ (fun _ => 165) (fun j : ℕ => κ + (y + 1023 / 32 * j)) (fun _ => le_rfl) le_rfl fun _ => le_rfl)
    ((Mixed.bell (κ + y) le_rfl).smul (6 * piece y)) |>.mono (fun z => ?_) (by rw [mul_one])
  by_cases c : y + 8 ≤ z - κ
  swap
  · rw [ind_neg c, mul_zero]; exact zero_le
  rw [ind_pos c, mul_one]
  simp only [← sub_sub _ κ]
  generalize (z : ℝ) - κ = x at c ⊢
  generalize s₂ = s at h1 h2 ⊢
  have v : 298502059 ≤ s ^ 2 - 165 ^ 2 := by nlinarith
  have s0 : 0 < s := by linarith
  have root := root_le s0 v
  set m := (s ^ 2 - 165 ^ 2) / s ^ 2 * x with hm
  set w := 165 ^ 2 * (s ^ 2 - 165 ^ 2) / s ^ 2 with hw
  set K := 1023 / 32 / 43300 / (165 * √(2 * π)) * exp (-x ^ 2 / (2 * s ^ 2)) with hK
  have r1 : (s ^ 2 - 165 ^ 2) / s ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (by norm_num)
  have r2 : 1 - 8 / 87700 ≤ (s ^ 2 - 165 ^ 2) / s ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have ym : y ≤ m := by
    rcases le_total 0 (y + 8) with d | d <;> nlinarith
  have ew : w = 165 ^ 2 * ((s ^ 2 - 165 ^ 2) / s ^ 2) := mul_div_assoc ..
  have w0 : 0 < w := by rw [ew]; nlinarith
  have K0 : 0 < K := by positivity
  have hs := half_sum (u := w / (1023 / 32) ^ 2) (c := (m - y) / (1023 / 32)) (ew ▸ (narrow_facts r1 r2).1)
    (ew ▸ (narrow_facts r1 r2).2) (by have := sub_nonneg.2 ym; positivity)
  have e1 (j : ℕ) : -((j : ℝ) - (m - y) / (1023 / 32)) ^ 2 / (2 * (w / (1023 / 32) ^ 2)) = -(y + 1023 / 32 * j - m) ^ 2 / (2 * w) := by
    field_simp; ring
  have e2 : -((m - y) / (1023 / 32)) ^ 2 / (2 * (w / (1023 / 32) ^ 2)) = -(y - m) ^ 2 / (2 * w) := by
    field_simp; ring
  simp only [e1, e2] at hs
  have sm : Summable fun j : ℕ => exp (-(y + 1023 / 32 * j - m) ^ 2 / (2 * w)) :=
    (summable_half (u := w / (1023 / 32) ^ 2) (by positivity) ((m - y) / (1023 / 32))).congr fun j => by rw [e1]
  clear_value m w
  have main : Smoothing.density s x ≤ K * (∑' j : ℕ, exp (-(y + 1023 / 32 * j - m) ^ 2 / (2 * w)) + 6 * exp (-(y - m) ^ 2 / (2 * w))) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right root (by norm_num)).trans hs) K0.le)
    rw [Smoothing.density, hK]
    have : 0 < √(2 * π) := by positivity
    field_simp
    norm_num
  refine (ENNReal.ofReal_le_ofReal main).trans ?_
  rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity), ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (sm.mul_left K),
    mul_left_comm, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_assoc 6 (piece y)]
  subst hm hw
  exact add_le_add (ENNReal.tsum_le_tsum fun j => piece_bell h1 h2) (mul_le_mul_right (piece_bell h1 h2) _)
end MoulinMajority.Live.Hints
