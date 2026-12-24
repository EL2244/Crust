import LowerBounds.Reject.Counts.Main
import LowerBounds.Reject.Check.Witness.Local
/-! # Two parties that cut their boxes: the counts are near the truth, and an error lowers them

Each of two parties with a stock key part keeps the responses that lie `b` inside its box, at the inner half-width 262,045,
so that every sum verifies. At `b = 196` the test has no error and passes once in 6.8 attempts, against the count 6.7. At
`b = 160` it meets the premises of `ErrorCount` and passes once in 4.8 attempts, against the count 3.8. This is also the
control: with an error the count 6.7 fails. -/
noncomputable section
namespace LowerBounds.Reject.Counts
open Classical Common Finset Check
open scoped ENNReal

/-- Two parties with stock key parts, each keeping the responses that lie `b` inside its box. -/
def cuts (b : ℕ) (chal : PMF {c // IsChallenge c}) : Game {c // IsChallenge c} (Vec 5 ℤ) (Vec 5 ℤ) (Vec 5 ℤ) 2 where
  chal := chal
  party c _ := boxParty c.1 (boxInt 5 (-4) 8) (262045 + b)
  acc c x := ∏ j, boxCut c.1 (262045 + b) b (x j)
  acc_le c x := prod_le_one' fun j _ => by unfold boxCut; split <;> simp

theorem beyond {c : Fin 256 → ℤ} (hc : IsChallenge c) {b K : ℕ} (hK : cnt 49 49 (196 - (b + 1)) = K) :
    mean (boxInt 5 (-4) 8) (fun s => if ∀ i, |scale c s i| ≤ b then 0 else 1) ≤ 2560 * ((K : ℝ≥0∞) / 9 ^ 49) := by
  let ind : Fin (5 * 256) → ℤ → Vec 5 ℤ → ℝ≥0∞ := fun i m s => if (b : ℤ) + 1 ≤ m * scale c s i then 1 else 0
  refine (mean_mono (g := fun s => ∑ i, (ind i 1 s + ind i (-1) s)) _ fun s _ => ?_).trans (le_of_eq ?_)
  · by_cases h : ∀ i, |scale c s i| ≤ b
    · rw [if_pos h]; exact zero_le
    · rw [if_neg h]
      obtain ⟨i, hi⟩ := not_forall.1 h
      refine le_trans ?_ (single_le_sum (f := fun i => ind i 1 s + ind i (-1) s) (fun _ _ => zero_le) (mem_univ i))
      rcases lt_abs.1 (not_le.1 hi) with h1 | h1
      · exact le_add_right (if_pos (by omega)).ge
      · exact le_add_left (if_pos (by omega)).ge
  · have : mean (boxInt 5 (-4) 8) (fun s => ∑ i, (ind i 1 s + ind i (-1) s)) =
        ∑ i, mean (boxInt 5 (-4) 8) fun s => ind i 1 s + ind i (-1) s := by
      unfold mean
      simp only [mul_sum]
      exact Summable.tsum_finsetSum fun i _ => ENNReal.summable
    have hm : ∀ i m, m = 1 ∨ m = -1 → mean (boxInt 5 (-4) 8) (ind i m) = (K : ℝ≥0∞) / 9 ^ 49 := fun i m h =>
      mean_signed hc i h _ hK
    rw [this]
    simp only [mean_add, hm _ 1 (Or.inl rfl), hm _ (-1) (Or.inr rfl)]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← two_mul, ← mul_assoc]
    norm_num

theorem cut_keeps (c : Fin 256 → ℤ) (κ : PMF (Vec 5 ℤ)) (a b : ℕ) (ha : 1 ≤ a) {q : ℝ≥0∞}
    (hbad : mean κ (fun s => if ∀ i, |scale c s i| ≤ b then 0 else 1) ≤ q) :
    (∑' z, wBox a b z) * (1 - q) ≤ mean (boxParty c κ a).state (boxCut c a b) := by
  have hw : 2 * a - 1 + 1 = 2 * a := by omega
  have hg : 1 - q ≤ mean κ fun s => if ∀ i, |scale c s i| ≤ b then (1 : ℝ≥0∞) else 0 := by
    rw [tsub_le_iff_right]
    refine le_trans (le_of_eq ?_) (add_le_add le_rfl hbad)
    rw [← mean_add]
    exact (mean_const κ 1).symm.trans (congrArg _ (funext fun s => by split_ifs <;> simp))
  refine (mul_le_mul_of_nonneg_left hg zero_le).trans ?_
  rw [mean_state, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun z => ?_
  rw [← mean_mul_left]
  refine mean_mono _ fun u _ => ?_
  split_ifs with hu
  · rw [mul_one, shown_boxCut, wBox_eq, boxInt_apply, hw]
    by_cases h : ∀ i, -(a : ℤ) + 1 + b ≤ z i ∧ z i ≤ a - b
    · rw [if_pos h, if_pos h, if_pos fun i => ?_]
      have h1 := h i
      have h2 := abs_le.1 (hu i)
      simp only [Pi.sub_apply]
      omega
    · rw [if_neg h, if_neg h]
  · simp

theorem rate_le {x y e A B : ℕ} (hy : 0 < y) (hB : 0 < B) (h : A * (1000 * y ^ e) ^ 2 ≤ B * (999 * x ^ e) ^ 2) :
    ENNReal.ofReal (A / B) ≤ (((x : ℝ≥0∞) / y) ^ e * (1 - 1 / 1000)) ^ 2 := by
  have h1 : (A : ℝ) / B ≤ (((x : ℝ) / y) ^ e * (1 - 1 / 1000)) ^ 2 := by
    rw [div_pow, show (1 : ℝ) - 1 / 1000 = 999 / 1000 by norm_num, div_mul_div_comm, div_pow,
      div_le_div_iff₀ (by positivity) (by positivity), mul_comm ((y : ℝ) ^ e), mul_comm ((x : ℝ) ^ e), mul_comm _ (B : ℝ)]
    exact_mod_cast h
  refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_sub _ (by positivity),
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_one,
    ENNReal.ofReal_ofNat]

/-- The cuts verify, err by at most `ε` and pass with chance at least `A / B`. -/
theorem cuts_meet (chal : PMF {c // IsChallenge c}) {b K A B : ℕ} {ε : ℝ≥0∞} (hK : cnt 49 49 (196 - (b + 1)) = K)
    (h1 : 2560 * ((K : ℝ≥0∞) / 9 ^ 49) ≤ 1 / 1000) (h2 : 2 * (2560 * ((K : ℝ≥0∞) / 9 ^ 49)) ≤ ε) (hB : 0 < B)
    (h : A * (1000 * (262045 + b) ^ 1280) ^ 2 ≤ B * (999 * 262045 ^ 1280) ^ 2) :
    (∀ c, Lands ((cuts b chal).party c) ((cuts b chal).acc c) Verifies) ∧
    (cuts b chal).KeyFreeWithin (fun c j => l1Measure ((cuts b chal).party c j).key) ε ∧
    ENNReal.ofReal (A / B) ≤ (cuts b chal).pass := by
  refine ⟨fun c x _ hx => ?_, local_meets _ (fun c _ => boxCut c.1 (262045 + b) b) (fun c _ y => ?_) (fun _ _ => rfl) _
    fun c j => ?_, ?_⟩
  · clear h
    have h : ∀ j i, -((262045 + b : ℕ) : ℤ) + 1 + b ≤ ((x j).2 + scale c.1 (x j).1) i ∧
        ((x j).2 + scale c.1 (x j).1) i ≤ ((262045 + b : ℕ) : ℤ) - b := fun j => by
      by_contra h
      have h0 : boxCut c.1 (262045 + b) b (x j) = 0 := by rw [boxCut, if_neg h]
      rw [show (cuts b chal).acc c x = ∏ j, boxCut c.1 (262045 + b) b (x j) from rfl] at hx
      exact hx (prod_eq_zero (mem_univ j) h0)
    refine (size_lt_iff _).2 fun i => ?_
    have h0 := h 0 i
    have h1 := h 1 i
    rw [Fin.sum_univ_two]
    show |((x 0).2 + scale c.1 (x 0).1) i + ((x 1).2 + scale c.1 (x 1).1) i| < 524092
    rw [abs_lt]; omega
  · unfold boxCut; split <;> simp
  · exact (boxCut_err c.1 (boxInt 5 (-4) 8) (262045 + b) b (by omega) _
      (h1.trans (by rw [one_div]; exact ENNReal.inv_le_inv.2 (by norm_num))) (beyond c.2 hK)).trans
      (mul_le_mul_of_nonneg_right h2 zero_le)
  · refine (mean_const chal _).ge.trans (mean_mono _ fun c _ => ?_)
    have hk := cut_keeps c.1 (boxInt 5 (-4) 8) (262045 + b) b (by omega) ((beyond c.2 hK).trans h1)
    rw [wBox_mass _ _ (by omega), Nat.add_sub_cancel] at hk
    refine (rate_le (by omega) hB h).trans ((pow_le_pow_left₀ zero_le hk 2).trans (le_of_eq ?_))
    unfold passUnder
    rw [mean_each]
    simp only [cuts, ← prod_mul_distrib]
    rw [tsum_pi_prod fun (_ : Fin 2) y => (boxParty c.1 (boxInt 5 (-4) 8) (262045 + b)).state y * boxCut c.1 (262045 + b) b y,
      prod_const, card_univ, Fintype.card_fin]
    rfl

/-- With no error, two parties pass at least once in 6.8 attempts. -/
theorem exact_cuts (chal : PMF {c // IsChallenge c}) :
    (∀ c, Lands ((cuts 196 chal).party c) ((cuts 196 chal).acc c) Verifies) ∧
    (cuts 196 chal).KeyFreeWithin (fun c j => l1Measure ((cuts 196 chal).party c j).key) 0 ∧
    ENNReal.ofReal ((10 : ℕ) / (68 : ℕ)) ≤ (cuts 196 chal).pass :=
  cuts_meet chal (K := 0) (by rw [cnt_fast]; decide +kernel) (by simp) (by simp) (by norm_num) (by decide +kernel)

theorem small_160 : 2560 * (((522333760754974404260340 : ℕ) : ℝ≥0∞) / 9 ^ 49) ≤ 1 / 2 ^ 64 := by
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_natCast,
    ENNReal.toReal_one]
  norm_num

/-- With an error of `2^-63`, two parties pass at least once in 4.8 attempts, more often than exact simulation allows. -/
theorem error_cuts (chal : PMF {c // IsChallenge c}) :
    (∀ c, Lands ((cuts 160 chal).party c) ((cuts 160 chal).acc c) Verifies) ∧
    (cuts 160 chal).KeyFreeWithin (fun c j => l1Measure ((cuts 160 chal).party c j).key) (1 / 2 ^ 63) ∧
    ENNReal.ofReal ((10 : ℕ) / (48 : ℕ)) ≤ (cuts 160 chal).pass := by
  refine cuts_meet chal (K := 522333760754974404260340) (by rw [cnt_fast]; decide +kernel) (small_160.trans ?_)
    ((mul_le_mul_of_nonneg_left small_160 zero_le).trans ?_) (by norm_num) (by decide +kernel) <;>
  · rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one]
    norm_num

end LowerBounds.Reject.Counts
