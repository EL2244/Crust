import Refine.GlazeJoined.Statement.Numbers
import Refine.Glaze.Proof.Parts.Units
import Refine.Glaze.Proof.Parts.Derive
/-! # The exponent and the power of the coin -/
noncomputable section
namespace Refine.GlazeJoined.Numeric
open Real Finset
open Glaze (rounded rounded_real log_two_lo log_two_hi)

/-! ## The exponent -/
theorem log_near (a : ℚ) (h : |(a : ℝ)| ≤ 3 / 16) : |log (1 - a) + ((∑ i ∈ range 50, a ^ (i + 1) / (i + 1) : ℚ) : ℝ)| ≤ 1 / 2 ^ 120 := by
  have z := Real.abs_log_sub_add_sum_range_le (h.trans_lt (by norm_num)) 50
  push_cast
  rw [add_comm]
  refine z.trans ((div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) h _) (by norm_num : (0 : ℝ) < 13 / 16) (by linarith)).trans (by norm_num))
theorem log_m (M : ℝ) (a : ℚ) (m : ℤ) (h : |(a : ℝ)| ≤ 3 / 16) (e : M = 2 ^ 3 * (1 - a))
    (q : let s := ∑ i ∈ range 50, a ^ (i + 1) / (i + 1)
      (s + 1 / 2 ^ 120) * 2 ^ 100 ≤ (3 * 2 ^ 100 - m) * (966106166171702452789019208761976768099341 / 2 ^ 140) ∧
      (3 * 2 ^ 100 - m - 1) * (966106166171702452789019208761976768099345 / 2 ^ 140) ≤ (s - 1 / 2 ^ 120) * 2 ^ 100 ∧ m + 1 ≤ 3 * 2 ^ 100) :
    (m : ℝ) ≤ 2 ^ 100 * logb 2 M ∧ 2 ^ 100 * logb 2 M ≤ m + 1 := by
  have z := abs_le.1 (log_near a h)
  have l := Glaze.log_pos
  have a1 : (0 : ℝ) < 1 - a := by linarith [(abs_le.1 h).2]
  obtain ⟨q1, q2, q3⟩ := q
  generalize (∑ i ∈ range 50, a ^ (i + 1) / (i + 1) : ℚ) = s at *
  have q1 := (Rat.cast_le (K := ℝ)).2 q1
  have q2 := (Rat.cast_le (K := ℝ)).2 q2
  have q3 : (m : ℝ) + 1 ≤ 3 * 2 ^ 100 := by exact_mod_cast q3
  push_cast at q1 q2
  rw [e, logb, log_mul (by norm_num) a1.ne', log_pow, ← mul_div_assoc, le_div_iff₀ l, div_le_iff₀ l]
  push_cast
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left log_two_lo (show (0 : ℝ) ≤ 3 * 2 ^ 100 - m by linarith)]
  · nlinarith [mul_le_mul_of_nonneg_left log_two_hi (show (0 : ℝ) ≤ 3 * 2 ^ 100 - m - 1 by linarith)]
theorem per_square : ∃ ε : ℝ, 0 ≤ ε ∧ ε ≤ 1 ∧ 2 ^ 150 / (2 * (sigma : ℝ) ^ 2 * log 2) = 16605880064005514135954460904090 + ε := by
  have lo := log_two_lo
  have hi := log_two_hi
  have s : (sigma : ℝ) = 7873920 := by norm_num [sigma]
  refine ⟨_, ?_, ?_, (add_sub_cancel _ _).symm⟩
  · rw [s, sub_nonneg, le_div_iff₀ (by positivity [Glaze.log_pos])]; norm_num at hi ⊢; linarith
  · rw [s, sub_le_iff_le_add, div_le_iff₀ (by positivity [Glaze.log_pos])]; norm_num at lo ⊢; linarith
theorem exponent_near (L : Layout) (M : ℝ) (h : (L.logM : ℝ) ≤ 2 ^ 100 * logb 2 M ∧ 2 ^ 100 * logb 2 M ≤ L.logM + 1) (h0 : 0 ≤ L.logM ∧ L.logM ≤ 2 ^ 102) (gap : ℤ) :
    (exponent L gap : ℝ) / 2 ^ 100 ≤ ideal M gap ∧ (ideal M gap < 128 → ideal M gap - 2⁻¹ ^ 95 ≤ exponent L gap / 2 ^ 100) := by
  obtain ⟨ε, e0, e1, e⟩ := per_square
  have r := abs_le.1 (rounded_real (gap * 2 ^ 14 * 16605880064005514135954460904090) (s := 64) (by norm_num))
  have v : (gap : ℝ) / (2 * sigma ^ 2 * log 2) = (gap * 16605880064005514135954460904090 + gap * ε) / 2 ^ 150 := by
    rw [← mul_add, ← e]; field_simp
  have m0 : (0 : ℝ) ≤ L.logM := by exact_mod_cast h0.1
  have m1 : (L.logM : ℝ) ≤ 2 ^ 102 := by exact_mod_cast h0.2
  unfold exponent ideal
  rw [v]
  push_cast at r ⊢
  generalize (rounded (gap * 16384 * 16605880064005514135954460904090) 64 : ℝ) = R at *
  generalize (gap : ℝ) = g at *
  have up : g * ε ≤ max g 0 := by rcases le_total g 0 with c | c <;> [rw [max_eq_right c]; rw [max_eq_left c]] <;> nlinarith
  have dn : min g 0 ≤ g * ε := by rcases le_total g 0 with c | c <;> [rw [min_eq_left c]; rw [min_eq_right c]] <;> nlinarith
  generalize g * ε = d at *
  constructor
  · rw [div_le_iff₀ (by norm_num), max_le_iff]
    refine ⟨?_, mul_nonneg (le_max_left _ _) (by norm_num)⟩
    rcases le_total g (-2 ^ 50) with c | c
    · exact le_trans (by norm_num at *; linarith) (mul_nonneg (le_max_left _ _) (by norm_num))
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by norm_num))
      have : -2 ^ 50 ≤ d := le_trans (le_min c (by norm_num)) dn
      norm_num at *; linarith
  · intro c
    have c := (le_max_right _ _).trans_lt c
    have g1 : g ≤ 14 * 2 ^ 50 := by
      by_contra n
      have n := not_le.1 n
      have : 0 ≤ d := le_trans (le_min (by linarith) le_rfl) dn
      linarith [h.1]
    have : d ≤ 14 * 2 ^ 50 := up.trans (max_le g1 (by norm_num))
    rw [sub_le_iff_le_add, max_le_iff]
    refine ⟨add_nonneg (div_nonneg (le_max_right _ _) (by norm_num)) (by norm_num), ?_⟩
    refine le_trans ?_ (add_le_add_left (div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num)) _)
    norm_num at *; linarith
theorem narrow_m : (narrow.logM : ℝ) ≤ 2 ^ 100 * logb 2 6.5 ∧ 2 ^ 100 * logb 2 6.5 ≤ narrow.logM + 1 :=
  log_m _ (3 / 16) _ (by norm_num [abs_le]) (by norm_num) (by decide +kernel)
theorem wide_m : (wide.logM : ℝ) ≤ 2 ^ 100 * logb 2 7.5 ∧ 2 ^ 100 * logb 2 7.5 ≤ wide.logM + 1 :=
  log_m _ (1 / 16) _ (by norm_num [abs_le]) (by norm_num) (by decide +kernel)

/-! ## The power -/
/-- The nested form of the series: after i turns it holds the terms from 28 - i on. -/
def nested (t : ℝ) : ℕ → ℝ | 0 => 1 | i + 1 => 1 - t * nested t i / (28 - i)
theorem nested_sum (t : ℝ) : nested t 28 = ∑ m ∈ range 29, (-t) ^ m / m.factorial := by
  simp only [nested, sum_range_succ, sum_range_zero, Nat.factorial]
  push_cast
  ring
theorem nested_mem {t : ℝ} (h : 0 ≤ t ∧ t ≤ 0.7) (i : ℕ) (hi : i ≤ 28) : 0 ≤ nested t i ∧ nested t i ≤ 1 := by
  induction i with
  | zero => simp [nested]
  | succ i ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    have k : (1 : ℝ) ≤ 28 - i := by have : (i : ℝ) ≤ 27 := by exact_mod_cast (by omega : i ≤ 27)
                                    linarith
    have : t * nested t i / (28 - i) ≤ 1 := by rw [div_le_one (by linarith)]; nlinarith
    have : 0 ≤ t * nested t i / (28 - i) := div_nonneg (mul_nonneg h.1 a) (by linarith)
    rw [nested]; constructor <;> linarith
def turns (T : ℤ) (n : ℕ) : ℤ := (List.range n).foldl (fun a (i : ℕ) => 2 ^ 120 - rounded (rounded (T * a) 120 * (2 ^ 120 / (28 - i))) 120) (2 ^ 120)
theorem turns_near (T : ℤ) (h : 0 ≤ (T : ℝ) / 2 ^ 120 ∧ (T : ℝ) / 2 ^ 120 ≤ 0.7) (i : ℕ) (hi : i ≤ 28) :
    |(turns T i : ℝ) - 2 ^ 120 * nested (T / 2 ^ 120) i| ≤ 8 := by
  induction i with
  | zero => norm_num [turns, nested]
  | succ i ih =>
    have e := abs_le.1 (ih (by omega))
    obtain ⟨a, b⟩ := nested_mem h i (by omega)
    rw [turns, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← turns, nested]
    have r1 := abs_le.1 (rounded_real (T * turns T i) (s := 120) (by norm_num))
    have r2 := abs_le.1 (rounded_real (rounded (T * turns T i) 120 * (2 ^ 120 / (28 - i))) (s := 120) (by norm_num))
    have k : (0 : ℤ) < 28 - i := by omega
    have q1 : (2 ^ 120 / (28 - i) : ℤ) * (28 - i) ≤ 2 ^ 120 := Int.ediv_mul_le _ k.ne'
    have q2 : 2 ^ 120 < (2 ^ 120 / (28 - i) + 1 : ℤ) * (28 - i) := Int.lt_ediv_add_one_mul_self _ k
    generalize (2 ^ 120 / (28 - i) : ℤ) = Q at *
    have q1 : (Q : ℝ) * (28 - i) ≤ 2 ^ 120 := by exact_mod_cast q1
    have q2 : (2 : ℝ) ^ 120 < (Q + 1) * (28 - i) := by exact_mod_cast q2
    have k : (1 : ℝ) ≤ 28 - i := by exact_mod_cast k
    rw [Int.cast_mul, mul_div_right_comm] at r1
    rw [Int.cast_mul, mul_div_assoc] at r2
    rw [Int.cast_sub]
    generalize (rounded (rounded (T * turns T i) 120 * Q) 120 : ℝ) = z at *
    generalize (rounded (T * turns T i) 120 : ℝ) = y at *
    generalize (turns T i : ℝ) = A at *
    generalize nested (T / 2 ^ 120) i = n at *
    generalize (T : ℝ) / 2 ^ 120 = t at *
    have u : ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ t * n / (28 - i) = t * n * u ∧ 0 ≤ u - Q / 2 ^ 120 ∧ (u - Q / 2 ^ 120) * 2 ^ 120 ≤ 1 := by
      have p : (0 : ℝ) < 28 - i := by linarith
      refine ⟨(28 - i)⁻¹, inv_pos.2 p, inv_le_one_of_one_le₀ k, div_eq_mul_inv _ _, ?_, ?_⟩
      · rw [sub_nonneg, div_le_iff₀ (by norm_num), inv_mul_eq_div, le_div_iff₀ p]; exact q1
      · rw [sub_mul, div_mul_cancel₀ _ (by norm_num), inv_mul_eq_div, sub_le_iff_le_add, div_le_iff₀ p]; linarith
    obtain ⟨u, u0, u1, eu, w0, w1⟩ := u
    rw [eu]
    generalize ew : u - Q / 2 ^ 120 = w at *
    have eq : (Q : ℝ) / 2 ^ 120 = u - w := by linarith
    rw [eq] at r2
    have c1 : |y - 2 ^ 120 * (t * n)| ≤ 6.1 := by rw [abs_le]; constructor <;> nlinarith [h.1, h.2]
    have tn : 0 ≤ t * n ∧ t * n ≤ 0.7 := ⟨mul_nonneg h.1 a, by nlinarith [h.1, h.2]⟩
    have c2 : |(y - 2 ^ 120 * (t * n)) * (u - w)| ≤ 6.1 * 1 := by
      have : 0 ≤ u - w := by rw [← eq]; exact div_nonneg (by nlinarith) (by norm_num)
      rw [abs_mul]; exact mul_le_mul c1 (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _) (by norm_num)
    have c3 : 0 ≤ t * n * (w * 2 ^ 120) ∧ t * n * (w * 2 ^ 120) ≤ 0.7 * 1 :=
      ⟨mul_nonneg tn.1 (by positivity), mul_le_mul tn.2 w1 (by positivity) (by norm_num)⟩
    have c2 := abs_le.1 c2
    push_cast
    rw [abs_le]; constructor <;> nlinarith
theorem power_near (x : ℤ) (h0 : 0 ≤ x) (h1 : x < 2 ^ 100) : |(power x : ℝ) / 2 ^ 120 - ((2 : ℝ) ^ (-(x / 2 ^ 100 : ℝ)) + 2⁻¹ ^ 110)| ≤ 2⁻¹ ^ 116 := by
  have lo := log_two_lo
  have hi := log_two_hi
  have x0 : (0 : ℝ) ≤ x := by exact_mod_cast h0
  have x1 : (x : ℝ) ≤ 2 ^ 100 := by exact_mod_cast h1.le
  have r := abs_le.1 (rounded_real (x * 2 ^ 20 * 58966440806378323534486035691038621099) (s := 126) (by norm_num))
  have n0 := Glaze.rounded_nonneg 126 (show 0 ≤ x * 2 ^ 20 * 58966440806378323534486035691038621099 by positivity)
  have e : power x = turns (rounded (x * 2 ^ 20 * 58966440806378323534486035691038621099) 126) 28 + 2 ^ 10 := rfl
  generalize rounded (x * 2 ^ 20 * 58966440806378323534486035691038621099) 126 = T at *
  have n0 : (0 : ℝ) ≤ T := by exact_mod_cast n0
  push_cast at r
  have ht : 0 ≤ (T : ℝ) / 2 ^ 120 ∧ (T : ℝ) / 2 ^ 120 ≤ 0.7 := ⟨by positivity, by linarith⟩
  have a := abs_le.1 (turns_near T ht 28 le_rfl)
  have s : |(T : ℝ) / 2 ^ 120 - x / 2 ^ 100 * log 2| ≤ 1 / 2 ^ 120 := by
    rw [abs_le]; constructor <;> nlinarith [mul_le_mul_of_nonneg_left lo x0, mul_le_mul_of_nonneg_left hi x0]
  generalize (T : ℝ) / 2 ^ 120 = t at *
  have z := Real.exp_bound (x := -t) (by rw [abs_neg, abs_le]; constructor <;> linarith [ht.1, ht.2]) (n := 29) (by norm_num)
  have z : |exp (-t) - nested t 28| ≤ 6 / 2 ^ 120 := by
    rw [nested_sum]
    refine z.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (show |-t| ≤ 0.7 by rw [abs_neg, abs_of_nonneg ht.1]; exact ht.2) _)
      (by positivity)).trans (by norm_num [Nat.factorial]))
  have d : |exp (-t) - exp (-(x / 2 ^ 100 * log 2))| ≤ 1 / 2 ^ 120 := by
    have one {a b : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) : exp (-a) - exp (-b) ≤ |a - b| := by
      have e1 := add_one_le_exp (-b - -a)
      have e2 : exp (-b) = exp (-a) * exp (-b - -a) := by rw [← exp_add]; congr 1; ring
      have e3 := exp_le_one_iff.2 (neg_nonpos.2 ha)
      have e4 := exp_pos (-a)
      have := neg_abs_le (a - b)
      nlinarith [abs_nonneg (a - b)]
    have p : 0 ≤ x / 2 ^ 100 * log 2 := mul_nonneg (by positivity) Glaze.log_pos.le
    exact abs_le.2 ⟨by linarith [one ht.1 p, abs_sub_comm t (x / 2 ^ 100 * log 2)], (one p ht.1).trans s⟩
  rw [e, rpow_def_of_pos two_pos, show log 2 * -(x / 2 ^ 100 : ℝ) = -(x / 2 ^ 100 * log 2) by ring]
  have z := abs_le.1 z
  have d := abs_le.1 d
  push_cast
  rw [abs_le]; constructor <;> linarith

theorem coin' : Coin := by
  refine ⟨fun _ _ _ _ _ => Iff.rfl, fun x hx => ?_, power_near⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact exponent_near _ _ narrow_m (by decide)
  · exact exponent_near _ _ wide_m (by decide)

end Refine.GlazeJoined.Numeric
