import Pingo.Squares.Statement.Entries
import Refine.Glaze.Statement.Parts.Ranges
/-! # The constants of the score are the model's roundings -/
noncomputable section
namespace Refine.Pingo.Pins
open Finset Real _root_.Pingo _root_.Pingo.Coin

def series : ℚ := ∑ i ∈ range 140, (1 / 2 : ℚ) ^ (i + 1) / (i + 1)
/-- Bounds on delta, 2^-140 apart from the series. -/
def lo : ℚ := (series - 1 / 2 ^ 140) / 256
def hi : ℚ := (series + 1 / 2 ^ 140) / 256
theorem delta_mem : (lo : ℝ) ≤ delta ∧ delta ≤ (hi : ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 2) (by norm_num [abs_of_pos]) 140
  have e : Real.log (1 - 1 / 2) = -Real.log 2 := by rw [show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
  have s : (series : ℝ) = ∑ i ∈ range 140, (1 / 2 : ℝ) ^ (i + 1) / (i + 1) := by unfold series; push_cast; rfl
  rw [e, ← s, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), show ((1 / 2 : ℝ) ^ (140 + 1) / (1 - 1 / 2)) = 1 / 2 ^ 140 by norm_num] at h
  have := abs_le.1 h
  unfold lo hi delta; push_cast
  constructor <;> linarith [this.1, this.2]
theorem small : 0 < lo ∧ hi ≤ 1 / 256 := by decide +kernel
theorem lo_pos : (0 : ℝ) < lo := by exact_mod_cast small.1
theorem hi_le : (hi : ℝ) ≤ 1 / 256 := by have : ((hi : ℚ) : ℝ) ≤ ((1 / 256 : ℚ) : ℝ) := by exact_mod_cast small.2
                                         simpa using this
theorem round_of {x : ℝ} {a b : ℚ} {N : ℤ} (ha : (a : ℝ) ≤ x) (hb : x ≤ b) (h : (N : ℚ) - 1 / 2 ≤ a ∧ b < N + 1 / 2) : round x = N := by
  have h1 : (((N : ℚ) - 1 / 2 : ℚ) : ℝ) ≤ a := by exact_mod_cast h.1
  have h2 : (b : ℝ) < (((N : ℚ) + 1 / 2 : ℚ) : ℝ) := by exact_mod_cast h.2
  push_cast at h1 h2
  rw [round_eq, Int.floor_eq_iff]; constructor <;> linarith

theorem half_eq : ∀ r ∈ rows.take 10, round (2 ^ 51 * (r.Bt : ℝ) ^ 2 * delta) =
    Glaze.rounded (r.Bt * r.Bt * 58966440806378323534486035691038621100) 83 := by
  have t : ∀ r ∈ rows.take 10, let N := Glaze.rounded (r.Bt * r.Bt * 58966440806378323534486035691038621100) 83
      (N : ℚ) - 1 / 2 ≤ 2 ^ 51 * (r.Bt : ℚ) ^ 2 * lo ∧ 2 ^ 51 * (r.Bt : ℚ) ^ 2 * hi < N + 1 / 2 := by decide +kernel
  intro r hr
  refine round_of ?_ ?_ (t r hr) <;> push_cast <;> gcongr
  exacts [delta_mem.1, delta_mem.2]

/-- The first n terms of the exponential series. -/
def taylor (n : ℕ) (x : ℚ) : ℚ := ∑ m ∈ range n, x ^ m / m.factorial
theorem exp_near (n : ℕ) (hn : 0 < n) (x : ℚ) (h : |x| ≤ 1) : |exp x - taylor n x| ≤ (2 * |x| ^ n : ℚ) := by
  have := Real.exp_bound (x := (x : ℝ)) (by exact_mod_cast h) hn
  unfold taylor; push_cast
  refine this.trans ?_
  rw [mul_comm]; gcongr
  have f : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
  have g : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith
def eLo : ℚ := taylor 16 lo - 2 * lo ^ 16 - 1
def eHi : ℚ := taylor 16 hi + 2 * hi ^ 16 - 1
theorem exp_mem : (eLo : ℝ) ≤ exp delta - 1 ∧ exp delta - 1 ≤ eHi := by
  have l : lo ≤ hi := by exact_mod_cast delta_mem.1.trans delta_mem.2
  have s := small
  have a := abs_le.1 (exp_near 16 (by norm_num) lo (by rw [abs_of_pos s.1]; linarith [s.2]))
  have b := abs_le.1 (exp_near 16 (by norm_num) hi (by rw [abs_of_pos (by linarith [s.1])]; linarith [s.2]))
  rw [abs_of_pos s.1] at a
  rw [abs_of_pos (by linarith [s.1] : 0 < hi)] at b
  have m1 := exp_le_exp.2 delta_mem.1
  have m2 := exp_le_exp.2 delta_mem.2
  unfold eLo eHi; push_cast at a b ⊢
  constructor <;> linarith [a.1, b.2]

def upList : List ℤ := [0, 1207289910674101925331493, 1634432808012152287431, 1475133454021221026, 998520111918420, 540719843991,
  244009398, 94383, 31]
theorem ups_eq : Squares.ups = upList := by
  have t : 0 < eLo ∧ ∀ k : Fin 8, (upList[k.val + 1]! : ℚ) ≤ 2 ^ 80 * lo ^ (k.val + 1) / ((k.val + 1).factorial * eHi) ∧
      2 ^ 80 * hi ^ (k.val + 1) / ((k.val + 1).factorial * eLo) < upList[k.val + 1]! + 1 := by decide +kernel
  have p : (0 : ℝ) < eLo := Rat.cast_pos.2 t.1
  have lp := lo_pos
  have dp : 0 < delta := lp.trans_le delta_mem.1
  have e : ∀ k : Fin 8, ⌊2 ^ 80 * delta ^ (k.val + 1) / ((k.val + 1).factorial * (exp delta - 1))⌋ = upList[k.val + 1]! := fun k => by
    have h1 : ((upList[k.val + 1]! : ℚ) : ℝ) ≤ ((2 ^ 80 * lo ^ (k.val + 1) / ((k.val + 1).factorial * eHi) : ℚ) : ℝ) := Rat.cast_le.2 (t.2 k).1
    have h2 : ((2 ^ 80 * hi ^ (k.val + 1) / ((k.val + 1).factorial * eLo) : ℚ) : ℝ) < ((upList[k.val + 1]! + 1 : ℚ) : ℝ) := Rat.cast_lt.2 (t.2 k).2
    generalize upList[k.val + 1]! = N at h1 h2 ⊢
    push_cast at h1 h2
    have q : 0 < exp delta - 1 := p.trans_le exp_mem.1
    rw [Int.floor_eq_iff]
    obtain ⟨d1, d2⟩ := delta_mem
    obtain ⟨e1, e2⟩ := exp_mem
    generalize (lo : ℝ) = a, (hi : ℝ) = b, (eLo : ℝ) = c, (eHi : ℝ) = d, exp delta - 1 = E, delta = x at *
    have f : (0 : ℝ) < (k.val + 1).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
    have w : (0 : ℝ) ≤ 2 ^ 80 := by positivity
    exact ⟨h1.trans (div_le_div₀ (mul_nonneg w (pow_nonneg dp.le _)) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lp.le d1 _) w)
        (mul_pos f q) (mul_le_mul_of_nonneg_left e2 f.le)),
      lt_of_le_of_lt (div_le_div₀ (mul_nonneg w (pow_nonneg (dp.le.trans d2) _)) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dp.le d2 _) w)
        (mul_pos f p) (mul_le_mul_of_nonneg_left e1 f.le)) h2⟩
  unfold Squares.ups
  rw [funext e]; decide +kernel

/-- sinh(x)/x - 1 lies near x^2/6 + x^4/120. -/
theorem sinh_near (x : ℝ) (h0 : 0 < x) (h1 : x ≤ 1) : |sinh x / x - 1 - (x ^ 2 / 6 + x ^ 4 / 120)| ≤ x ^ 6 := by
  have a := abs_le.1 (Real.exp_bound (x := x) (by rw [abs_of_pos h0]; exact h1) (n := 7) (by norm_num))
  have b := abs_le.1 (Real.exp_bound (x := -x) (by rw [abs_neg, abs_of_pos h0]; exact h1) (n := 7) (by norm_num))
  simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial, abs_neg, abs_of_pos h0] at a b
  norm_num at a b
  have p : 0 < x ^ 7 := by positivity
  have e : sinh x / x - 1 - (x ^ 2 / 6 + x ^ 4 / 120) = (sinh x - (x + x ^ 3 / 6 + x ^ 5 / 120)) / x := by field_simp; ring
  rw [e, abs_div, abs_of_pos h0, div_le_iff₀ h0, sinh_eq, abs_le, show x ^ 6 * x = x ^ 7 by ring]
  constructor <;> nlinarith [a.1, a.2, b.1, b.2]
theorem log_near (y : ℚ) (h0 : 0 < y) (h1 : y ≤ 1 / 2) : |log (1 + y) - (y - y ^ 2 / 2 : ℚ)| ≤ (2 * y ^ 3 : ℚ) := by
  have p : (0 : ℝ) < y := by exact_mod_cast h0
  have q : (y : ℝ) ≤ 1 / 2 := by have : ((y : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast h1
                                 simpa using this
  have := Real.abs_log_sub_add_sum_range_le (x := -(y : ℝ)) (by rw [abs_neg, abs_of_pos p]; linarith) 2
  simp only [sum_range_succ, range_zero, sum_empty, abs_neg, abs_of_pos p, sub_neg_eq_add] at this
  push_cast
  rw [show log (1 + y) - ((y : ℝ) - y ^ 2 / 2) = 0 + (-(y : ℝ)) ^ (0 + 1) / ((0 : ℕ) + 1) + (-(y : ℝ)) ^ (1 + 1) / ((1 : ℕ) + 1) + log (1 + y) by
    push_cast; ring]
  refine this.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have : 0 < (y : ℝ) ^ 3 := by positivity
  rw [show (y : ℝ) ^ (2 + 1) = y ^ 3 from rfl]
  nlinarith [mul_le_mul_of_nonneg_left q this.le]
def yLo : ℚ := (lo / 2048) ^ 2 / 6 + (lo / 2048) ^ 4 / 120 - (hi / 2048) ^ 6
def yHi : ℚ := (hi / 2048) ^ 2 / 6 + (hi / 2048) ^ 4 / 120 + (hi / 2048) ^ 6
theorem offset_eq : round (2 ^ 80 * Scores.offset) = 260138115340208 := by
  have t : (0 < yLo ∧ yLo ≤ 1 / 2 ∧ 0 < yHi ∧ yHi ≤ 1 / 2 ∧ 0 < yLo - yLo ^ 2 / 2 - 2 * yLo ^ 3) ∧
      ((260138115340208 : ℤ) : ℚ) - 1 / 2 ≤ 2 ^ 80 * (2 / hi * (yLo - yLo ^ 2 / 2 - 2 * yLo ^ 3)) ∧
      2 ^ 80 * (2 / lo * (yHi - yHi ^ 2 / 2 + 2 * yHi ^ 3)) < ((260138115340208 : ℤ) : ℚ) + 1 / 2 := by decide +kernel
  obtain ⟨⟨t1, t2, t3, t4, t5⟩, t6⟩ := t
  have lp := lo_pos
  have dp : 0 < delta := lp.trans_le delta_mem.1
  obtain ⟨d1, d2⟩ := delta_mem
  set x : ℝ := 2⁻¹ ^ 11 * delta with hx
  have x1 : (lo : ℝ) / 2048 ≤ x := by rw [hx]; linarith
  have x2 : x ≤ (hi : ℝ) / 2048 := by rw [hx]; linarith
  have xp : 0 < x := by positivity
  have s := abs_le.1 (sinh_near x xp (by linarith [hi_le]))
  have m2 : ((lo : ℝ) / 2048) ^ 2 ≤ x ^ 2 ∧ x ^ 2 ≤ ((hi : ℝ) / 2048) ^ 2 := ⟨by gcongr, by gcongr⟩
  have m4 : ((lo : ℝ) / 2048) ^ 4 ≤ x ^ 4 ∧ x ^ 4 ≤ ((hi : ℝ) / 2048) ^ 4 := ⟨by gcongr, by gcongr⟩
  have m6 : x ^ 6 ≤ ((hi : ℝ) / 2048) ^ 6 := by gcongr
  have y1 : 1 + (yLo : ℝ) ≤ sinh x / x := by unfold yLo; push_cast; linarith [s.1, m2.1, m4.1]
  have y2 : sinh x / x ≤ 1 + (yHi : ℝ) := by unfold yHi; push_cast; linarith [s.2, m2.2, m4.2]
  have p : (0 : ℝ) < yLo := by exact_mod_cast t1
  have l1 := (abs_le.1 (log_near yLo t1 t2)).1
  have l2 := (abs_le.1 (log_near yHi t3 t4)).2
  have g1 := log_le_log (by linarith) y1
  have g2 := log_le_log (by linarith) y2
  have p5 : (0 : ℝ) < ((yLo - yLo ^ 2 / 2 - 2 * yLo ^ 3 : ℚ) : ℝ) := by exact_mod_cast t5
  push_cast at l1 l2 p5
  refine round_of ?_ ?_ t6 <;> unfold Scores.offset <;> rw [← hx] <;> push_cast <;> gcongr <;> linarith

end Refine.Pingo.Pins
