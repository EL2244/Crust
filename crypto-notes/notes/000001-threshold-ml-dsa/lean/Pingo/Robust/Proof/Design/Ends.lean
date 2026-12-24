import Pingo.Robust.Proof.Design.Shells
import Pingo.Scores.Proof.Ends

/-! # The ends of the shells, at twelve bits

The upper ends use the bounds on the upper tail in lean/Pingo/Scores/Proof/Ends.lean. For the lower end of shell 0, integration by parts gives the lower tail as a series with
positive terms, whose rest is at most its first term. -/
noncomputable section
namespace Pingo.Robust.Proof.Design
open MeasureTheory Real Finset Glaze
open Scores (tail cut chance start ends ranks)
open Scores.Proof (odds odds_pos poly expLo expHi expLo_le le_expHi root_mem chiTotal_eq chiTotal_pos tail_le lt_tail integrable_part)

/-- `∫₀^r x^k e^{-x²/2} dx`. -/
def lowerPart (k : ℕ) (r : ℝ) : ℝ := ∫ x in (0 : ℝ)..r, x ^ k * exp (-x ^ 2 / 2)

theorem lowerPart_step (k : ℕ) (r : ℝ) : (k + 1) * lowerPart k r = r ^ (k + 1) * exp (-r ^ 2 / 2) + lowerPart (k + 2) r := by
  have d : ∀ x ∈ Set.uIcc 0 r, HasDerivAt (fun x : ℝ => x ^ (k + 1) * exp (-x ^ 2 / 2))
      ((k + 1) * (x ^ k * exp (-x ^ 2 / 2)) - x ^ (k + 2) * exp (-x ^ 2 / 2)) x := fun x _ => by
    refine ((hasDerivAt_pow (k + 1) x).fun_mul (((hasDerivAt_pow 2 x).fun_neg.div_const 2).exp)).congr_deriv ?_
    simp only [Nat.add_sub_cancel]; push_cast; ring
  have i (k : ℕ) := (integrable_part k).intervalIntegrable (a := 0) (b := r)
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt d (((i k).const_mul _).sub (i _))
  rw [intervalIntegral.integral_sub ((i k).const_mul _) (i _), intervalIntegral.integral_const_mul, zero_pow k.succ_ne_zero] at this
  unfold lowerPart; linarith

theorem lowerPart_nonneg {r : ℝ} (h : 0 ≤ r) (k : ℕ) : 0 ≤ lowerPart k r :=
  intervalIntegral.integral_nonneg h fun _ hx => mul_nonneg (pow_nonneg hx.1 _) (exp_pos _).le

theorem lowerPart_le {r : ℝ} (h : 0 ≤ r) {k : ℕ} (hk : r ^ 2 ≤ k) : lowerPart k r ≤ r ^ (k + 1) * exp (-r ^ 2 / 2) := by
  have i (k : ℕ) := (integrable_part k).intervalIntegrable (a := 0) (b := r)
  have a : lowerPart (k + 2) r ≤ r ^ 2 * lowerPart k r := by
    rw [lowerPart, lowerPart, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on h (i _) ((i k).const_mul _) fun x hx => ?_
    rw [pow_add, mul_comm (x ^ k), mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1 hx.2 2) (mul_nonneg (pow_nonneg hx.1 _) (exp_pos _).le)
  nlinarith [lowerPart_step k r, mul_le_mul_of_nonneg_right hk (lowerPart_nonneg h k)]

/-- The first `j` terms of the series, with `t` times the next power for the rest. -/
def lowSeries (r t : ℚ) : ℕ → ℕ → ℚ
  | 0, k => t * r ^ (k + 1)
  | j + 1, k => (r ^ (k + 1) + lowSeries r t j (k + 2)) / (k + 1)

theorem lowSeries_mem {r : ℚ} (h : 0 ≤ r) (j : ℕ) : ∀ k : ℕ, r ^ 2 ≤ k →
    lowSeries r 0 j k * exp (-(r : ℝ) ^ 2 / 2) ≤ lowerPart k r ∧ lowerPart k r ≤ lowSeries r 1 j k * exp (-(r : ℝ) ^ 2 / 2) := by
  have h' : (0 : ℝ) ≤ r := Rat.cast_nonneg.2 h
  induction j with
  | zero => exact fun k hk => by
              simp only [lowSeries]; push_cast
              exact ⟨by rw [zero_mul, zero_mul]; exact lowerPart_nonneg h' k, by rw [one_mul]; exact lowerPart_le h' (by exact_mod_cast hk)⟩
  | succ j ih =>
    intro k hk
    obtain ⟨a, b⟩ := ih (k + 2) (by push_cast; linarith)
    have s := lowerPart_step k r
    have p : (0 : ℝ) < k + 1 := by positivity
    simp only [lowSeries]; push_cast
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ p, le_div_iff₀ p]
    constructor <;> linarith

theorem tail_lower {r : ℝ} (h : 0 ≤ r) : tail 257 r = 1 - lowerPart 256 r / (odds 128 * √(π / 2)) := by
  rw [Scores.Proof.tail_eq dim h, chiTotal_eq]; rfl

theorem low_checked : let s : ℚ := 37657 / 2 ^ 12; let r : ℚ := 37658 / 2 ^ 12
    lowSeries s 1 20 256 < 2⁻¹ ^ 86 * odds 128 * 1.253314 * expLo (s ^ 2 / 2) ∧
      2⁻¹ ^ 86 * odds 128 * 1.2533143 * expHi (r ^ 2 / 2) < lowSeries r 0 20 256 := by decide +kernel

/-- The lower end of shell 0 lies strictly between 37,657 and 37,658 in units of `2⁻¹²`. -/
theorem edge_zero_mem : 37657 / 2 ^ 12 < edge 0 ∧ edge 0 < 37658 / 2 ^ 12 := by
  obtain ⟨a, b⟩ := low_checked
  have o : (0 : ℝ) < odds 128 := Rat.cast_pos.2 (odds_pos _)
  have w : (0 : ℝ) < odds 128 * √(π / 2) := mul_pos o (by linarith [root_mem.1])
  have cancel (x : ℝ) : exp (x ^ 2 / 2) * exp (-x ^ 2 / 2) = 1 := by rw [← exp_add, ← exp_zero]; congr 1; ring
  have lev : cut + (1 - 2 * cut) * chance 0 = 1 - 2⁻¹ ^ 86 := by rw [Scores.Proof.chance_zero, cut]; ring
  generalize hs : (37657 / 2 ^ 12 : ℚ) = s at a
  generalize hr : (37658 / 2 ^ 12 : ℚ) = r at b
  have s0 : 0 ≤ s ∧ s ^ 2 ≤ (256 : ℕ) := by rw [← hs]; norm_num
  have r0 : 0 ≤ r ∧ r ^ 2 ≤ (256 : ℕ) := by rw [← hr]; norm_num
  have es : (37657 / 2 ^ 12 : ℝ) = s := by rw [← hs]; norm_num
  have er : (37658 / 2 ^ 12 : ℝ) = r := by rw [← hr]; norm_num
  have a' := (Rat.cast_lt (K := ℝ)).2 a
  have b' := (Rat.cast_lt (K := ℝ)).2 b
  have e1 := expLo_le (x := s ^ 2 / 2) (by positivity)
  have e2 := le_expHi (x := r ^ 2 / 2) (by positivity) (by have := r0.2; push_cast at this; linarith)
  rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat, Rat.cast_ofScientific] at a' b'
  push_cast at e1 e2
  rw [es, er]
  refine ⟨lt_edge ?_, edge_lt' ?_⟩
  · rw [lev, tail_lower (Rat.cast_nonneg.2 s0.1), sub_lt_sub_iff_left, div_lt_iff₀ w]
    refine (lowSeries_mem s0.1 20 256 s0.2).2.trans_lt ?_
    refine (mul_lt_mul_of_pos_right a' (exp_pos _)).trans_le ?_
    calc _ ≤ 2⁻¹ ^ 86 * odds 128 * √(π / 2) * exp ((s : ℝ) ^ 2 / 2) * exp (-(s : ℝ) ^ 2 / 2) := by
          refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left e1 (by positivity)).trans ?_) (exp_pos _).le
          gcongr; exact root_mem.1
      _ = _ := by rw [mul_assoc, cancel, mul_one, mul_assoc]
  · rw [lev, tail_lower (Rat.cast_nonneg.2 r0.1), sub_lt_sub_iff_left, lt_div_iff₀ w]
    refine lt_of_lt_of_le ?_ (lowSeries_mem r0.1 20 256 r0.2).1
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right b' (exp_pos _))
    calc _ = 2⁻¹ ^ 86 * odds 128 * √(π / 2) * exp ((r : ℝ) ^ 2 / 2) * exp (-(r : ℝ) ^ 2 / 2) := by
          rw [mul_assoc _ (exp _), cancel, mul_one, mul_assoc]
      _ ≤ _ := by gcongr; exact root_mem.2

/-- The uncut tail chance at the end of shell `l`. -/
def level (l : ℕ) : ℚ := 2⁻¹ ^ 86 + (1 - 2 * 2⁻¹ ^ 86) * (start (l + 1) / 2 ^ 32)

theorem level_cast (l : ℕ) : (level l : ℝ) = cut + (1 - 2 * cut) * chance (l + 1) := by
  rw [level, cut, chance, ranks, Nat.cast_pow]; push_cast; rfl

theorem checked : ∀ l < 16, let r : ℚ := ends l / 2 ^ 12; let s : ℚ := (ends l - 1) / 2 ^ 12
    2 ≤ s ∧ r ≤ 64 ∧ 0 < level l ∧ poly r 128 + odds 128 ≤ 0.999999 * level l * odds 128 * 1.253314 * expLo (r ^ 2 / 2) ∧
      level l * odds 128 * 1.2533143 * expHi (s ^ 2 / 2) < poly s 128 := by decide +kernel

/-- Each upper end lies strictly between two multiples of `2⁻¹²`. -/
theorem edge_succ_mem {l : ℕ} (hl : l < 16) : (ends l - 1 : ℝ) < 2 ^ 12 * edge (l + 1) ∧ 2 ^ 12 * edge (l + 1) < ends l := by
  obtain ⟨a, b, c, d, e⟩ := checked l hl
  have le : ((ends l - 1) / 2 ^ 12 : ℚ) ≤ ends l / 2 ^ 12 := by gcongr; linarith
  have lt : ((0.999999 * level l : ℚ) : ℝ) < level l := Rat.cast_lt.2 (by linarith)
  have h1 := edge_lt' ((tail_le (a.trans le) (by positivity) d).trans_lt (lt.trans_eq (level_cast l)))
  have h2 := lt_edge ((level_cast l).symm.trans_lt (lt_tail a (le.trans b) c.le e))
  push_cast at h1 h2
  constructor <;> linarith

theorem endsHold : Ends := fun l hl => by
  refine ⟨?_, by have := edge_succ_mem hl; rw [Int.ceil_eq_iff]; push_cast; exact ⟨this.1, this.2.le⟩⟩
  rw [Int.floor_eq_iff]
  rcases l with _ | l
  · have := edge_zero_mem
    simp only [lows]; push_cast
    constructor <;> linarith [this.1, this.2]
  · have := edge_succ_mem (l := l) (by omega)
    have p : ∀ l < 16, 1 ≤ ends l := by decide
    rw [lows, Int.cast_natCast, Nat.cast_sub (p l (by omega)), Nat.cast_one]
    constructor <;> linarith [this.1, this.2]

end Pingo.Robust.Proof.Design
