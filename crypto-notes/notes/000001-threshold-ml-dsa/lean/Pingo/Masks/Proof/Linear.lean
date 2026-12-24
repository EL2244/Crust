import Pingo.Masks.Proof.Bits
import Pingo.Masks.Proof.Logs
/-! # The masses of a piece -/
noncomputable section
namespace Pingo.Masks.Proof
open Common Finset Function Classical
open scoped ENNReal

/-- The number of pairs below `W` with `u + u' + 1 = t`. -/
def tri (W : ℕ) (t : ℤ) : ℕ := (min t (2 * W - t)).toNat

theorem count_pairs (W : ℕ) (t : ℤ) :
    ∑ u ∈ range W, ∑ u' ∈ range W, (if (u + u' + 1 : ℤ) = t then 1 else 0 : ℕ) = tri W t := by
  have inner (u : ℕ) : ∑ u' ∈ range W, (if (u + u' + 1 : ℤ) = t then 1 else 0 : ℕ) =
      if u ∈ Ico (t - W).toNat t.toNat then 1 else 0 := by
    split_ifs with h
    · rw [mem_Ico] at h
      rw [sum_eq_single (t - u - 1).toNat (fun u' _ hu => if_neg (by omega)) fun hu => absurd (mem_range.2 (by omega)) hu,
        if_pos (by omega)]
    · rw [mem_Ico] at h
      exact sum_eq_zero fun u' hu => if_neg (by have := mem_range.1 hu; omega)
  rw [sum_congr rfl fun u _ => inner u, ← card_filter, filter_mem_eq_inter, range_eq_Ico, Ico_inter_Ico, Nat.card_Ico, tri]
  omega

/-- The mass of a piece as a real number. -/
def pr (k : ℕ) (s : ℤ) : ℝ := (piece k s).toReal

theorem pr_nonneg (k : ℕ) (s : ℤ) : 0 ≤ pr k s := ENNReal.toReal_nonneg
theorem piece_eq (k : ℕ) (s : ℤ) : piece k s = .ofReal (pr k s) := (ENNReal.ofReal_toReal ((piece k).apply_ne_top s)).symm
theorem pr_neg (k : ℕ) (s : ℤ) : pr k (-s) = pr k s := by rw [pr, piece_neg, pr]

theorem pr_eq (k : ℕ) (y : ℤ) : pr k y = ∑ β ∈ range 33, binom β * tri (2 ^ k) (y - 2 ^ k * (β - 17)) / 4 ^ k := by
  have e (β : ℕ) : ∑ u ∈ range (2 ^ k), (2⁻¹ : ℝ≥0∞) ^ k * ∑ u' ∈ range (2 ^ k), ind ((2 ^ k * (β - 17) + u + u' + 1 : ℤ) = y) =
      2⁻¹ ^ k * (tri (2 ^ k) (y - 2 ^ k * (β - 17)) : ℕ) := by
    rw [← mul_sum, ← count_pairs]
    push_cast
    refine congrArg _ (sum_congr rfl fun u _ => sum_congr rfl fun u' _ => ?_)
    split_ifs with h
    · exact ind_pos (by omega)
    · exact ind_neg (by omega)
  rw [pr, ← mean_ind_eq, mean_piece]
  simp only [e]
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun β _ => by finiteness, mul_sum]
  refine sum_congr rfl fun β _ => ?_
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, binom]
  rw [show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num, inv_pow, inv_pow]
  field_simp

theorem tri_cell (W c β : ℕ) {x : ℤ} (h0 : 0 ≤ x) (h1 : x ≤ W) : (tri W (W * (c - 17) + x - W * (β - 17)) : ℝ) =
    (if c = β then (x : ℝ) else 0) + if c = β + 1 then (W - x : ℝ) else 0 := by
  have e : (W * (c - 17) + x - W * (β - 17) : ℤ) = W * (c - β) + x := by ring
  have w : (0 : ℤ) ≤ W := Int.natCast_nonneg W
  have : (tri W (W * (c - β) + x) : ℤ) = (if c = β then x else 0) + if c = β + 1 then W - x else 0 := by
    rw [tri]
    split_ifs with a b b
    · omega
    · subst a; simp; omega
    · subst b; push_cast; rw [add_sub_cancel_left, mul_one]; omega
    · rcases lt_or_gt_of_ne a with a | a
      · have : (W : ℤ) * (c - β) ≤ W * (-1) := mul_le_mul_of_nonneg_left (by omega) w
        omega
      · have : (W : ℤ) * 2 ≤ W * (c - β) := mul_le_mul_of_nonneg_left (by omega) w
        omega
  rw [e]; exact_mod_cast this

theorem binom_zero {β : ℕ} (h : 32 < β) : binom β = 0 := by simp [binom, Nat.choose_eq_zero_of_lt h]

/-- The mass inside the cell that begins at knot `c`. -/
theorem pr_cell (k c : ℕ) {x : ℤ} (h0 : 0 ≤ x) (h1 : x ≤ 2 ^ k) :
    pr k (2 ^ k * (c - 17) + x) = (knot c * (2 ^ k - x) + knot (c + 1) * x) / 4 ^ k := by
  have t (β : ℕ) := tri_cell (2 ^ k) c β h0 (by exact_mod_cast h1)
  push_cast at t
  rw [pr_eq, ← sum_div]
  simp only [t, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq, mem_range]
  rw [add_comm]
  congr 2
  · rcases c with _ | c
    · simp [knot]
    · simp only [add_left_inj, sum_ite_eq, mem_range, knot]
      split_ifs with h
      · rfl
      · rw [binom_zero (by omega), zero_mul]
  · rw [knot]
    split_ifs with h
    · rfl
    · rw [binom_zero (by omega), zero_mul]

theorem piece_out {k : ℕ} {s : ℤ} (h : 17 * 2 ^ k ≤ |s|) : piece k s = 0 := by
  by_contra hs
  obtain ⟨st, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (show s ∈ (piece k).support from hs)
  exact absurd (range' k st 0) (not_lt.2 h)

theorem linear : Linear := fun k => ⟨fun c x hx => by
  simpa [pr] using pr_cell k c (x := x) (Int.natCast_nonneg x) (by exact_mod_cast hx), fun _ => piece_out⟩

/-! ## Knots -/

theorem knot_nonneg : ∀ c, 0 ≤ knot c | 0 => le_rfl | c + 1 => binom_nonneg c
theorem knot_pos {c : ℕ} (h1 : 1 ≤ c) (h2 : c ≤ 33) : 0 < knot c := by
  obtain ⟨c, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  exact binom_pos (by omega)
theorem knot_le_one : ∀ c, knot c ≤ 1
  | 0 => zero_le_one
  | c + 1 => by
    rw [knot, binom, div_le_one (by positivity)]
    exact_mod_cast Nat.choose_le_two_pow 32 c
theorem knot_one : knot 1 = 1 / 2 ^ 32 := by simp [knot, binom]
theorem knot_last : knot 33 = 1 / 2 ^ 32 := by simp [knot, binom]
theorem knot_end : knot 34 = 0 := binom_zero (by norm_num)
theorem knot_up {c : ℕ} (h1 : 1 ≤ c) (h2 : c ≤ 33) : knot (c + 1) ≤ 32 * knot c := by
  obtain ⟨c, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  have := binom_step (show c ≤ 32 by omega)
  have c0 : (0 : ℝ) ≤ c := c.cast_nonneg
  simp only [knot]
  nlinarith [binom_nonneg c, binom_nonneg (c + 1)]
theorem knot_down {c : ℕ} (h2 : c ≤ 32) : knot c ≤ 32 * knot (c + 1) := by
  rcases c with _ | c
  · exact mul_nonneg (by norm_num) (knot_nonneg _)
  have := binom_step (show c ≤ 32 by omega)
  have c0 : (c : ℝ) ≤ 31 := by exact_mod_cast (show c ≤ 31 by omega)
  simp only [knot]
  nlinarith [binom_nonneg c, binom_nonneg (c + 1)]

/-- Near an end the mass is `2^-32/W²` times the distance from it. -/
theorem pr_end {k : ℕ} {s : ℤ} (h : 16 * 2 ^ k ≤ |s|) : pr k s = max 0 (17 * 2 ^ k - |s| : ℝ) / (2 ^ 32 * 4 ^ k) := by
  rcases le_total (17 * 2 ^ k) |s| with o | o
  · rw [pr, piece_out o, max_eq_left (by rw [sub_nonpos]; exact_mod_cast o)]; simp
  · have e := pr_cell k 0 (x := 17 * 2 ^ k - |s|) (by linarith) (by linarith)
    rw [show (2 : ℤ) ^ k * ((0 : ℕ) - 17) + (17 * 2 ^ k - |s|) = -|s| by push_cast; ring, pr_neg] at e
    rw [show pr k s = pr k |s| by rcases abs_choice s with a | a <;> simp only [a, pr_neg], e,
      max_eq_right (by rw [sub_nonneg]; exact_mod_cast o), zero_add, knot_one]
    simp only [knot]; push_cast; field_simp; ring

end Pingo.Masks.Proof
