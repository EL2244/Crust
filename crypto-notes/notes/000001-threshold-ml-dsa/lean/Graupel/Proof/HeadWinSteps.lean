import Graupel.Proof.HeadWinBase
open Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Head.Win
open Finset Real Mldsa.LawG.VG

structure Even (O : ℕ → ℤ) (n : ℕ) : Prop where
  short : n ≤ 2688
  zero : O 0 = 0
  step : ∀ j < n, |4096 * O j - j * P4| ≤ 32768
def point (b : ℤ) (O : ℕ → ℤ) (j : ℕ) : ℝ := ((b + O j : ℤ) : ℝ) / natScale
def offset (O : ℕ → ℤ) (n j : ℕ) : ℝ := if j < n then O j / natScale else j * tau
def weight (b : ℤ) (O : ℕ → ℤ) (n : ℕ) : ℝ := ∑ j ∈ range n, exp (-point b O j)
def curved (b : ℤ) (O : ℕ → ℤ) (n : ℕ) : ℝ := ∑ j ∈ range n, exp (-point b O j) * plain (point b O j)

variable {O : ℕ → ℤ} {n : ℕ} {b : ℤ}
theorem Even.range (E : Even O n) {j : ℕ} (h : j < n) : 0 ≤ O j ∧ O j ≤ 229410387080 := by
  have a := abs_le.1 (E.step j h)
  have s := E.short
  have z := E.zero
  rw [tt_int] at a
  rcases j with _ | j <;> omega
theorem Even.apart (E : Even O n) : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, b + O i ≡ b + O j [ZMOD P4] → i = j := by
  intro i hi j hj h
  obtain ⟨k, hk⟩ := h.dvd
  have a := abs_le.1 (E.step i (mem_range.1 hi))
  have c := abs_le.1 (E.step j (mem_range.1 hj))
  have s := E.short
  have hi := mem_range.1 hi
  have hj := mem_range.1 hj
  rw [tt_int] at a c hk
  have d : -65536 ≤ 349707832321 * (4096 * k + i - j) ∧ 349707832321 * (4096 * k + i - j) ≤ 65536 := by
    constructor <;> linarith [a.1, a.2, c.1, c.2]
  omega
theorem Even.near (E : Even O n) : ∀ j < 2688, |offset O n j - j * tau| ≤ 2 / 10 ^ 10 := by
  intro j _
  unfold offset
  split_ifs with h
  · have a : ((|4096 * O j - j * P4| : ℤ) : ℝ) ≤ (32768 : ℤ) := Int.cast_le.2 (E.step j h)
    simp only [Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at a
    have p := nat_pos
    have e : (O j : ℝ) / natScale - j * tau = (4096 * (O j : ℝ) - j * P4) / (4096 * natScale) := by rw [tau]; field_simp
    rw [e, abs_div, abs_of_pos (by positivity : 0 < 4096 * natScale), div_le_iff₀ (by positivity)]
    exact a.trans (by linarith [nat_lo])
  · rw [sub_self, abs_zero]; positivity
theorem rebase (g : ℝ → ℝ) : ∑ j ∈ range n, exp (-point b O j) * g (point b O j) =
    exp (-(b / natScale)) * ∑ j ∈ range n, exp (-offset O n j) * g (b / natScale + offset O n j) := by
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have e : point b O j = b / natScale + offset O n j := by rw [point, offset, if_pos (mem_range.1 hj), Int.cast_add, add_div]
  rw [e, neg_add, exp_add, mul_assoc]
theorem weight_eq : weight b O n = exp (-(b / natScale)) * ∑ j ∈ range n, exp (-offset O n j) := by
  simpa only [mul_one, weight] using rebase (O := O) (n := n) (b := b) fun _ => 1
theorem weight_shift (s : ℤ) : weight (b - s) O n = exp (s / natScale) * weight b O n := by
  rw [weight_eq, weight_eq, ← mul_assoc, ← exp_add, Int.cast_sub, sub_div]; congr 2; ring
theorem weight_nonneg : 0 ≤ weight b O n := sum_nonneg fun _ _ => (exp_pos _).le

theorem weight_lo (T : Tails) (E : Even O n) (hn : 2319 ≤ n) (hb : b ≤ 47506772152) :
    192 / 10 ^ 25 ≤ 44 / 10 ^ 16 * (base * lift * weight b O n) := by
  have a := weights_lo E.near hn
  have v : (b : ℝ) / natScale ≤ 4 / 5 := by
    have : (b : ℝ) ≤ 47506772152 := by exact_mod_cast hb
    rw [div_le_iff₀ nat_pos]; linarith [nat_lo]
  have c : 0.4 ≤ exp (-((b : ℝ) / natScale)) := by
    have h := pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (-(1 / 5))] : (4 / 5 : ℝ) ≤ exp (-(1 / 5))) 4
    rw [← exp_nat_mul] at h
    exact le_trans (by norm_num) (h.trans (exp_le_exp.2 (by push_cast; linarith)))
  have d : 158 / 10 ^ 13 ≤ base := le_trans (by rw [nat_eq]; norm_num) base_lo
  have e : 0.4 * 700 ≤ weight b O n := by rw [weight_eq]; exact mul_le_mul c a (by norm_num) (exp_pos _).le
  have f := mul_le_mul d (lift_lo T) (by norm_num) base_pos.le
  have g := mul_le_mul f e (by norm_num) (le_trans (by norm_num) f)
  linarith

theorem curved_sub (c : ℝ) : ∑ j ∈ range n, exp (-point b O j) * (plain (point b O j) - c) =
    curved b O n - c * weight b O n := by
  simp only [curved, weight, mul_sub, sum_sub_distrib, sum_mul, mul_comm c]
theorem point_mem (E : Even O n) (h : -28700000000 ≤ b) (h' : b ≤ 112400000000) {j : ℕ} (hj : j < n) :
    point b O j ∈ Set.Icc (-0.69 : ℝ) 5.65 := by
  have r := E.range hj
  have lo : ((-28700000000 : ℤ) : ℝ) ≤ (b + O j : ℤ) := Int.cast_le.2 (by omega)
  have hi : ((b + O j : ℤ) : ℝ) ≤ (342300000000 : ℤ) := Int.cast_le.2 (by omega)
  rw [Int.cast_neg, Int.cast_ofNat] at lo
  rw [Int.cast_ofNat] at hi
  exact ⟨(le_div_iff₀ nat_pos).2 (by linarith [nat_lo]), (div_le_iff₀ nat_pos).2 (by linarith [nat_lo])⟩
theorem curved_near (C : Curve) (E : Even O n) (h : -28700000000 ≤ b) (h' : b ≤ 112400000000) :
    |curved b O n - weight b O n| ≤ 33 / 10 ^ 12 * weight b O n := by
  rw [← one_mul (weight b O n), ← curved_sub, one_mul, weight, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  rw [abs_mul, abs_of_pos (exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_right (C _ (point_mem E h h' (mem_range.1 hj))).1 (exp_pos _).le
theorem curved_shift (C : Steady) (E : Even O n) (h : -28700000000 ≤ b) (h' : b ≤ 112400000000) {s : ℤ}
    (g : -28700000000 ≤ b - s) (g' : b - s ≤ 112400000000) :
    |curved (b - s) O n - exp (s / natScale) * curved b O n| ≤ 27 / 10 ^ 12 * |s / natScale| * (exp (s / natScale) * weight b O n) := by
  rw [curved, curved, weight, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  have e : point (b - s) O j = point b O j - s / natScale := by simp only [point]; push_cast; ring
  have l := C _ (point_mem E h h' (mem_range.1 hj)) _ (point_mem E g g' (mem_range.1 hj))
  rw [show point (b - s) O j - point b O j = -(s / natScale) by rw [e]; ring, abs_neg] at l
  rw [show exp (-point (b - s) O j) = exp (s / natScale) * exp (-point b O j) by rw [← exp_add, e]; congr 1; ring, ← mul_assoc,
    ← mul_sub, abs_mul, abs_of_pos (mul_pos (exp_pos _) (exp_pos _)), mul_comm]
  exact mul_le_mul_of_nonneg_right l (mul_pos (exp_pos _) (exp_pos _)).le
theorem near_run (N : Near) (E : Even O n) :
    |∑ j ∈ range n, noiseChance (b + O j) - ∑ j ∈ range n, blur model (b + O j)| ≤ 192 / 10 ^ 25 := by
  rw [← sum_sub_distrib]
  exact N ℕ (range n) (fun j => b + O j) (by rw [card_range]; exact E.short.trans (by norm_num)) E.apart
end Graupel.Proof.Head.Win
