import Ogive.Proof.Integers.TotalPins
import Ogive.Proof.Integers.Mul
/-! # The series of the dither -/
noncomputable section
namespace Ogive.Ints
open Real Finset

theorem series_le (z : ℕ) : ∀ j, series z j ≤ RL / (20 - j)
  | 0 => le_rfl
  | j + 1 => by rw [series, show 20 - (j + 1) = 19 - j by omega]; exact Nat.sub_le _ _
theorem mul_le_left (a : ℕ) {z : ℕ} (h : z ≤ 2 ^ 127) : mul a z ≤ a :=
  Nat.le_of_mul_le_mul_left ((mul_near a z).1.trans ((Nat.mul_le_mul_left a h).trans_eq (mul_comm _ _))) (by positivity)
theorem mul_series_le {z j : ℕ} (h : z ≤ 2 ^ 127) (hj : j < 19) : mul (series z j) z ≤ RL / (19 - j) :=
  (mul_le_left _ h).trans ((series_le z j).trans (Nat.div_le_div_left (by omega) (by omega)))

/-- The first terms of the series of log(1 + x) / x, by Horner's rule. -/
def horner (x : ℝ) : ℕ → ℝ
  | 0 => 1 / 20
  | j + 1 => 1 / (19 - j) - horner x j * x
theorem horner_eq (x : ℝ) : horner x 19 * x = -∑ i ∈ range 20, (-x) ^ (i + 1) / (i + 1) := by
  simp only [horner, sum_range_succ, range_zero, sum_empty]
  push_cast
  ring
theorem horner_near {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 0.091) : |horner x 19 * x - log (1 + x)| ≤ 1 / 2 ^ 72 := by
  have := abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg, abs_of_nonneg h0]; linarith) 20
  rw [abs_neg, abs_of_nonneg h0, sub_neg_eq_add] at this
  rw [horner_eq, ← neg_add', abs_neg]
  refine this.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have := pow_le_pow_left₀ h0 h1 (20 + 1)
  norm_num at this ⊢
  linarith

theorem div_near {m : ℕ} (h : 0 < m) : ((RL / m : ℕ) : ℝ) ≤ 2 ^ 127 / log 2 * (1 / m) ∧ 2 ^ 127 / log 2 * (1 / m) - 2 ≤ (RL / m : ℕ) := by
  have p : (1 : ℝ) ≤ m := by exact_mod_cast h
  have a := (Nat.cast_le (α := ℝ)).2 (Nat.div_mul_le_self RL m)
  have b := (Nat.cast_le (α := ℝ)).2 (Nat.lt_mul_div_succ RL h).le
  obtain ⟨l, u⟩ := RL_mem
  generalize RL / m = s at *
  push_cast at a b
  rw [mul_one_div, le_div_iff₀ (by linarith), sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  constructor <;> linarith
theorem mul_cast (a b : ℕ) : (mul a b : ℝ) ≤ a * (b / 2 ^ 127) ∧ (a : ℝ) * (b / 2 ^ 127) ≤ mul a b + 4 := by
  have u : (2 ^ 127 * mul a b : ℝ) ≤ a * b := by exact_mod_cast (mul_near a b).1
  have l : (a * b : ℝ) ≤ 2 ^ 127 * (mul a b + 4) := by exact_mod_cast (mul_near a b).2.le
  constructor <;> linarith
/-- An error shrinks at each step. -/
theorem series_near {z : ℕ} (h : z ≤ 2 ^ 124) : ∀ j ≤ 19, |(series z j : ℝ) - 2 ^ 127 / log 2 * horner (z / 2 ^ 127) j| ≤ 5
  | 0, _ => by
    have := div_near (m := 20) (by norm_num)
    rw [Nat.cast_ofNat] at this
    rw [series, horner, abs_le]
    constructor <;> linarith [this.1, this.2]
  | j + 1, hj => by
    have ih := abs_le.1 (series_near h j (by omega))
    have d := div_near (m := 19 - j) (by omega)
    have a := mul_cast (series z j) z
    rw [series, horner, Nat.cast_sub (mul_series_le (h.trans (by norm_num)) (by omega))]
    rw [Nat.cast_sub (by omega : j ≤ 19), Nat.cast_ofNat] at d
    have x0 : (0 : ℝ) ≤ z / 2 ^ 127 := by positivity
    have x1 : (z : ℝ) / 2 ^ 127 ≤ 1 / 8 := by
      have : (z : ℝ) ≤ 2 ^ 124 := by exact_mod_cast h
      linarith
    generalize (z : ℝ) / 2 ^ 127 = x, 2 ^ 127 / log 2 = L, (1 : ℝ) / (19 - j) = c at *
    have e1 := mul_le_mul_of_nonneg_right ih.1 x0
    have e2 := mul_le_mul_of_nonneg_right ih.2 x0
    exact abs_le.2 ⟨by linarith [a.1, d.2], by linarith [a.2, d.1]⟩

/-- The value z, against the point of the dither times its slope. -/
theorem slope_near {g k : ℕ} (hg : g ∈ [3, 4]) (hk : k < 2 ^ 64) : let x : ℝ := mul (2 ^ 63 * k) (KAP g) / 2 ^ 127
    let y : ℝ := k / 2 ^ 64 * (2 ^ (1 / 2 ^ g : ℝ) - 1); x ≤ y ∧ y ≤ x + 5 / 2 ^ 127 ∧ y ≤ 0.091 := by
  intro x y
  obtain ⟨l, u, s⟩ := KAP_mem g hg
  have a := mul_cast (2 ^ 63 * k) (KAP g)
  have U0 : (0 : ℝ) ≤ k / 2 ^ 64 := by positivity
  have U1 : (k : ℝ) / 2 ^ 64 ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hk.le
  have e1 := mul_le_mul_of_nonneg_left l U0
  have e2 := mul_le_mul_of_nonneg_left u.le U0
  have e3 := mul_le_mul_of_nonneg_right U1 (show (0 : ℝ) ≤ KAP g + 1 by positivity)
  simp only [x, y]
  push_cast at a
  generalize (2 : ℝ) ^ (1 / 2 ^ g : ℝ) - 1 = κ at *
  exact ⟨by linarith [a.1], by linarith [a.2], by linarith⟩
theorem slope_le {g k : ℕ} (hg : g ∈ [3, 4]) (hk : k < 2 ^ 64) : mul (2 ^ 63 * k) (KAP g) ≤ 2 ^ 124 := by
  have := (slope_near hg hk).1.trans (slope_near hg hk).2.2
  rw [div_le_iff₀ (by positivity)] at this
  exact_mod_cast this.trans (by norm_num : _ ≤ (2 : ℝ) ^ 124)

/-- The last term of Total. -/
theorem dither_near {g k : ℕ} (hg : g ∈ [3, 4]) (hk : k < 2 ^ 64) : let z := mul (2 ^ 63 * k) (KAP g)
    (2 : ℝ) ^ (65 - g) * dither g (k / 2 ^ 64) - 102 / 100 ≤ (mul (series z 19) z >>> 62 : ℕ) ∧
      ((mul (series z 19) z >>> 62 : ℕ) : ℝ) ≤ 2 ^ (65 - g) * dither g (k / 2 ^ 64) + 2 / 100 := by
  intro z
  obtain ⟨a, b, c⟩ := slope_near hg hk
  have s := abs_le.1 (series_near (slope_le hg hk) 19 le_rfl)
  have m := mul_cast (series z 19) z
  have f := Fx.shift_real (mul (series z 19) z) 62
  have g5 : g ≤ 65 := by simp at hg; omega
  have e : 2 ^ (65 - g) * dither g (k / 2 ^ 64) = 2 ^ 127 / log 2 * log (1 + k / 2 ^ 64 * (2 ^ (1 / 2 ^ g : ℝ) - 1)) / 2 ^ 62 := by
    rw [dither, ← mul_assoc, ← pow_add, Nat.sub_add_cancel g5]; ring
  have L0 : 0 ≤ 2 ^ 127 / log 2 := (Nat.cast_nonneg _).trans RL_mem.1
  have L1 : 2 ^ 127 / log 2 ≤ 2 ^ 128 := RL_mem.2.le.trans (by unfold RL; norm_num)
  have x0 : (0 : ℝ) ≤ z / 2 ^ 127 := by positivity
  rw [e]
  change (z : ℝ) / 2 ^ 127 ≤ _ at a
  change _ ≤ (z : ℝ) / 2 ^ 127 + _ at b
  change _ ≤ (series z 19 : ℝ) - _ * horner (z / 2 ^ 127) 19 ∧ (series z 19 : ℝ) - _ * horner (z / 2 ^ 127) 19 ≤ _ at s
  generalize (z : ℝ) / 2 ^ 127 = x, (k : ℝ) / 2 ^ 64 * (2 ^ (1 / 2 ^ g : ℝ) - 1) = y, 2 ^ 127 / log 2 = L at *
  have h := abs_le.1 (horner_near x0 (a.trans c))
  have l1 : log (1 + x) ≤ log (1 + y) := log_le_log (by linarith) (by linarith)
  have l2 : log (1 + y) ≤ log (1 + x) + 5 / 2 ^ 127 := by
    have t := log_le_sub_one_of_pos (show 0 < (1 + y) / (1 + x) by have := x0.trans a; positivity)
    rw [log_div (by linarith) (by linarith), div_sub_one (by linarith)] at t
    have : (1 + y - (1 + x)) / (1 + x) ≤ 1 + y - (1 + x) := div_le_self (by linarith) (by linarith)
    linarith
  have n1 : L * (horner x 19 * x - log (1 + y)) ≤ 2 ^ 128 * (1 / 2 ^ 72) :=
    (mul_le_mul_of_nonneg_left (by linarith [h.2]) L0).trans (mul_le_mul_of_nonneg_right L1 (by positivity))
  have n2 : L * (log (1 + y) - horner x 19 * x) ≤ 2 ^ 128 * (1 / 2 ^ 72 + 5 / 2 ^ 127) :=
    (mul_le_mul_of_nonneg_left (by linarith [h.1]) L0).trans (mul_le_mul_of_nonneg_right L1 (by positivity))
  have e1 := mul_le_mul_of_nonneg_right s.1 x0
  have e2 := mul_le_mul_of_nonneg_right s.2 x0
  exact ⟨by linarith [f.1, m.2], by linarith [f.2, m.1]⟩
end Ogive.Ints
