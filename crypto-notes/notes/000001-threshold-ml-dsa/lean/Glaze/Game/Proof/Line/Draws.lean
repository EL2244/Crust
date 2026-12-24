import Glaze.Game.Statement.Line
import Glaze.Game.Proof.Heavy.Top
import Cost.Proof.Leak.All
/-! # The tools of the programs, their coins and numbers -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Heavy
open Finset hiding image
open Cost.Leak (expNeg)
open scoped ENNReal
variable {α β β' γ : Type}

/-- The binary places of vectors. Scalars have 640. -/
abbrev P : ℕ := 98304
/-- A constant at `k` places. -/
def fix (k : ℕ) (x : ℝ) : ℤ := ⌊2 ^ k * x⌋
/-- True with the chance `a/b`. -/
def chance (a b : ℕ) : PMF Bool := (Common.unif (Fin (b - 1 + 1))).map fun r => decide (r.val < a)
/-- True with a chance near `exp (-y/2^640)`. -/
def coin (y : ℤ) : PMF Bool := chance (expNeg y.toNat) (2 ^ 640)
def keepBy (y : ℤ) (x : α) : PMF (Option α) := (coin y).map fun b => if b then some x else none
/-- A draw from `p`, kept by the coin `ok`. -/
def tryBy (p : PMF β) (ok : β → PMF Bool) : PMF (Option β) := p.bind fun b => (ok b).map fun k => if k then some b else none
/-- The first kept draw among `n`. -/
def retry (n : ℕ) (p : PMF β) (ok : β → PMF Bool) (last : β) : PMF β := loop (tryBy p ok) (pure last) n
/-- A uniform integer from `lo` on, below `lo + 2^k`. -/
def evenBy (lo : ℤ) (k : ℕ) : PMF ℤ := (Common.unif (Fin (2 ^ k))).map fun r => lo + r.val
/-- Independent draws, which fail if one fails. -/
def allBy [Inhabited α] (n : ℕ) (p : Fin n → PMF (Option α)) : PMF (Option (Fin n → α)) :=
  (each n p).map fun x => if ∀ i, (x i).isSome then some fun i => (x i).getD default else none
/-- The power `2^k` of `x/2^640` is `Cost.Leak.squared k x`. This is the power 127 of `x/2^640 ≤ 1`. -/
def power127 (x : ℕ) : ℕ := (List.range 7).foldl (fun s k => s * Cost.Leak.squared k x / 2 ^ 640) (2 ^ 640)

/-! ## Coins -/
theorem Draws.mean_bool (p : PMF Bool) (φ : Bool → ℝ≥0∞) : mean p φ = p true * φ true + p false * φ false := by
  rw [mean, tsum_bool, add_comm]
theorem Draws.true_add_false (p : PMF Bool) : p true + p false = 1 := by simpa using (Draws.mean_bool p fun _ => 1).symm.trans (mean_const ..)
theorem Draws.apply_false (p : PMF Bool) : p false = 1 - p true :=
  ENNReal.eq_sub_of_add_eq (p.apply_ne_top _) ((add_comm ..).trans (Draws.true_add_false p))
theorem Draws.two_point {m c η A B : ℝ≥0∞} (h : c ≤ m + η ∧ m ≤ c + η) (A1 : A ≤ 1) (B1 : B ≤ 1) :
    m * A + (1 - m) * B ≤ c * A + (1 - c) * B + η := by
  have cut {s t D : ℝ≥0∞} (l : s ≤ t + η) (D1 : D ≤ 1) : s * D ≤ t * D + η :=
    (mul_le_mul_left l D).trans ((add_mul ..).trans_le (add_le_add_right (mul_le_of_le_one_right' D1) _))
  rcases le_total m c with l | l
  · rw [add_assoc]
    refine add_le_add (mul_le_mul_left l _) (cut (tsub_le_iff_right.2 ?_) B1)
    calc 1 ≤ 1 - c + c := le_tsub_add
      _ ≤ 1 - c + (m + η) := add_le_add_right h.1 _
      _ = _ := by ring
  · rw [add_right_comm]
    exact add_le_add (cut h.2 A1) (mul_le_mul_left (tsub_le_tsub_left l 1) _)
/-- Two coins with near chances. -/
theorem Draws.excess_bool {p p' : PMF Bool} {η : ℝ≥0∞} (h : p' true ≤ p true + η ∧ p true ≤ p' true + η) : Common.excess p p' ≤ η :=
  excess_le_of_means fun φ one => by
    rw [Draws.mean_bool, Draws.mean_bool, Draws.apply_false, Draws.apply_false p']
    exact Draws.two_point h (one _) (one _)
theorem chance_apply {a b : ℕ} (h : 0 < b) : chance a b true = min ((a : ℝ≥0∞) / b) 1 := by
  obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have b0 : ((b + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  have e : ∑ r : Fin (b + 1), ind (decide (r.val < a) = true) = (min a (b + 1) : ℕ) := by
    rw [Fin.sum_univ_eq_sum_range (fun r => ind (decide (r < a) = true))]
    simp only [ind, decide_eq_true_eq, sum_boole]
    congr 1
    rw [← card_range (min a (b + 1))]
    congr 1
    ext r; simp; omega
  rw [← mean_ind_eq, chance, mean_map, mean_unif]
  refine (congrArg₂ (· / ·) e (congrArg Nat.cast (Fintype.card_fin _))).trans ?_
  show ((min a (b + 1) : ℕ) : ℝ≥0∞) / (b + 1 : ℕ) = _
  rcases le_total a (b + 1) with l | l
  · rw [min_eq_left l, min_eq_left (ENNReal.div_le_of_le_mul (by rw [one_mul]; exact_mod_cast l))]
  · rw [min_eq_right l, ENNReal.div_self b0 (by simp), min_eq_right]
    rw [ENNReal.le_div_iff_mul_le (.inl b0) (.inl (by simp)), one_mul]; exact_mod_cast l
theorem Draws.ofReal_near {u v η : ℝ} (h : |u - v| ≤ η) : ENNReal.ofReal u ≤ .ofReal v + .ofReal η :=
  (ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 h).2])).trans ENNReal.ofReal_add_le
theorem Draws.ofReal_half (k : ℕ) : ENNReal.ofReal (2⁻¹ ^ k) = 2⁻¹ ^ k := by
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
theorem Draws.exp_neg_le (k : ℕ) : exp (-(k : ℝ)) ≤ 2⁻¹ ^ k := by
  rw [show -(k : ℝ) = k * (-1) by ring, exp_nat_mul]
  refine pow_le_pow_left₀ (exp_pos _).le ?_ _
  rw [exp_neg]
  exact inv_anti₀ two_pos (by linarith [add_one_le_exp (1 : ℝ)])
/-- The program's exponential, for any argument. -/
theorem Draws.expNeg_clamped (y : ℤ) : |(expNeg y.toNat : ℝ) / 2 ^ 640 - exp (-min (max (y / 2 ^ 640 : ℝ) 0) 1024)| ≤ 2⁻¹ ^ 616 := by
  have e : expNeg y.toNat = expNeg (min y.toNat (2 ^ 650)) := by simp only [expNeg, min_assoc, min_self]
  have n := (Cost.Leak.expNeg_near (min y.toNat (2 ^ 650))).2 (min_le_right ..)
  have c : ((y.toNat : ℕ) : ℝ) = max (y : ℝ) 0 := by
    rw [← Int.cast_natCast, Int.toNat_eq_max, Int.cast_max, Int.cast_zero]
  rw [← e, Nat.cast_min, c, Nat.cast_pow, Nat.cast_ofNat, show (2 : ℝ) ^ 650 = 1024 * 2 ^ 640 by norm_num] at n
  rw [show (2 : ℝ)⁻¹ ^ 616 = 2 ^ 24 / 2 ^ 640 by norm_num]
  have S0 : (0 : ℝ) < 2 ^ 640 := by positivity
  generalize (2 : ℝ) ^ 640 = S at *
  rw [← min_div_div_right S0.le, ← max_div_div_right S0.le, zero_div, mul_div_cancel_right₀ _ S0.ne'] at n
  rw [le_div_iff₀ S0, ← abs_of_pos S0, ← abs_mul, abs_of_pos S0, sub_mul, div_mul_cancel₀ _ S0.ne', mul_comm]
  exact n
theorem Draws.expNeg_close {y' : ℤ} {y : ℝ} (h : |y' / 2 ^ 640 - y| ≤ 2⁻¹ ^ 500 * (1 + |y|)) :
    |(expNeg y'.toNat : ℝ) / 2 ^ 640 - exp (-max y 0)| ≤ 2⁻¹ ^ 480 := by
  have a := Draws.expNeg_clamped y'
  generalize (y' / 2 ^ 640 : ℝ) = w at *
  have gap : |min (max w 0) 1024 - min (max y 0) 1024| ≤ 2⁻¹ ^ 500 * 2049 := by
    have s : (2 : ℝ)⁻¹ ^ 500 ≤ 1 / 4 := by norm_num
    have s0 : (0 : ℝ) < 2⁻¹ ^ 500 := by positivity
    generalize (2 : ℝ)⁻¹ ^ 500 = d at *
    by_cases m : |y| ≤ 2048
    · refine (abs_min_sub_min_le_max ..).trans (max_le ((abs_max_sub_max_le_abs ..).trans (h.trans (by gcongr; linarith))) (by simp; positivity))
    obtain ⟨lo, hi⟩ := abs_le.1 h
    rcases le_total 0 y with z | z
    · rw [abs_of_nonneg z] at m lo
      rw [min_eq_right (le_max_of_le_left (by nlinarith)), min_eq_right (le_max_of_le_left (by linarith))]
      simp; positivity
    · rw [abs_of_nonpos z] at m hi
      rw [max_eq_right (by nlinarith), max_eq_right z]
      simp; positivity
  have b := (Cost.Leak.exp_lip (a := min (max w 0) 1024) (b := min (max y 0) 1024) (by positivity) (by positivity)).trans gap
  have c : |exp (-min (max y 0) 1024) - exp (-max y 0)| ≤ 2⁻¹ ^ 1024 := by
    rcases le_total (max y 0) 1024 with l | l
    · rw [min_eq_left l]; simp
    · have := Draws.exp_neg_le 1024
      have p := exp_pos (-max y 0)
      have q : exp (-max y 0) ≤ exp (-1024) := exp_le_exp.2 (by linarith)
      rw [min_eq_right l, abs_of_nonneg (by linarith)]
      push_cast at this; linarith
  exact (abs_sub_le _ _ _).trans ((add_le_add a ((abs_sub_le _ _ _).trans (add_le_add b c))).trans (by norm_num))
theorem Draws.coin_apply (y : ℤ) : coin y true = .ofReal (expNeg y.toNat / 2 ^ 640) := by
  rw [coin, chance_apply (by positivity), min_eq_left (ENNReal.div_le_of_le_mul (by rw [one_mul]; exact Nat.cast_le.2 (Cost.Leak.expNeg_le _))),
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ← Cost.Leak.cast640, ENNReal.ofReal_natCast]
theorem Draws.min_exp (y : ℝ) : min (ENNReal.ofReal (exp (-y))) 1 = .ofReal (exp (-max y 0)) := by
  rcases le_total 0 y with z | z
  · rw [max_eq_left z, min_eq_left (ENNReal.ofReal_le_one.2 (exp_le_one_iff.2 (by linarith)))]
  · rw [max_eq_right z, min_eq_right (ENNReal.one_le_ofReal.2 (one_le_exp (by linarith)))]; simp
theorem coin_near {y' : ℤ} {y : ℝ} (h : |y' / 2 ^ 640 - y| ≤ 2⁻¹ ^ 500 * (1 + |y|)) :
    coin y' true ≤ min (.ofReal (exp (-y))) 1 + 2⁻¹ ^ 480 ∧ min (.ofReal (exp (-y))) 1 ≤ coin y' true + 2⁻¹ ^ 480 := by
  rw [Draws.coin_apply, Draws.min_exp, ← Draws.ofReal_half]
  exact ⟨Draws.ofReal_near (Draws.expNeg_close h), Draws.ofReal_near ((abs_sub_comm ..).trans_le (Draws.expNeg_close h))⟩
theorem keep_near {y' : ℤ} {y : ℝ} (h : |y' / 2 ^ 640 - y| ≤ 2⁻¹ ^ 500 * (1 + |y|)) (x : α) : Common.excess (keep y x) (keepBy y' x) ≤ 2⁻¹ ^ 480 :=
  excess_le_of_means fun φ one => by
    rw [Turned.mean_keep, keepBy, mean_map, Draws.mean_bool, Draws.apply_false]
    exact Draws.two_point (coin_near h) (one _) (one _)

/-! ## Numbers -/
theorem Draws.fold_near {N : ℕ} {f : ℕ → ℕ} {y B : ℝ} (N0 : 0 < N) (y0 : 0 ≤ y) (y1 : y ≤ 1)
    (h : ∀ k, f k ≤ N ∧ |(f k : ℝ) - N * y ^ 2 ^ k| ≤ 2 ^ k * (B + 1) - 1) (k : ℕ) :
    (List.range k).foldl (fun s k => s * f k / N) N ≤ N ∧
      |((List.range k).foldl (fun s k => s * f k / N) N : ℕ) - N * y ^ (2 ^ k - 1)| ≤ (2 ^ k - 1) * (B + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨le, near⟩ := ih
    obtain ⟨le', near'⟩ := h k
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range k).foldl (fun s k => s * f k / N) N = s at *
    generalize f k = g at *
    refine ⟨Nat.div_le_of_le_mul (Nat.mul_le_mul le le'), ?_⟩
    have d := Cost.Leak.div_lower (s * g) N N0
    have S0 : (0 : ℝ) < N := Nat.cast_pos.2 N0
    have f1 : (g : ℝ) ≤ N := Nat.cast_le.2 le'
    rw [Nat.cast_mul] at d
    rw [show 2 ^ (k + 1) - 1 = 2 ^ k - 1 + 2 ^ k by have := Nat.one_le_two_pow (n := k); omega, pow_add, pow_succ (2 : ℝ)]
    have z0 : 0 ≤ y ^ (2 ^ k - 1) := by positivity
    have z1 : y ^ (2 ^ k - 1) ≤ 1 := pow_le_one₀ y0 y1
    generalize y ^ (2 ^ k - 1) = z at *
    generalize y ^ 2 ^ k = z' at *
    have two : |(s : ℝ) * g / N - N * (z * z')| ≤ |s - N * z| + |g - N * z'| := by
      rw [show (s : ℝ) * g / N - N * (z * z') = (s - N * z) * (g / N) + (g - N * z') * z by field_simp; ring]
      refine (abs_add_le ..).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;> refine mul_le_of_le_one_right (abs_nonneg _) ?_
      · rwa [abs_of_nonneg (by positivity), div_le_one S0]
      · rwa [abs_of_nonneg z0]
    have := abs_le.1 (two.trans (add_le_add near near'))
    rw [abs_le]
    constructor <;> linarith [d.1, d.2]
theorem power127_near {x : ℕ} {y η : ℝ} (h : x ≤ 2 ^ 640) (y0 : 0 ≤ y) (y1 : y ≤ 1) (e : |x / 2 ^ 640 - y| ≤ η) :
    power127 x ≤ 2 ^ 640 ∧ |power127 x / 2 ^ 640 - y ^ 127| ≤ 127 * η + 2⁻¹ ^ 630 := by
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 2 ^ 640 := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; positivity
  have c : ((2 ^ 640 : ℕ) : ℝ) = S := Cost.Leak.cast640.trans hS.symm
  have scale (u v : ℝ) : |u - S * v| = |u / S - v| * S := by
    rw [← abs_of_pos S0, ← abs_mul, abs_of_pos S0, sub_mul, div_mul_cancel₀ _ S0.ne', mul_comm]
  rw [← hS] at e ⊢
  have B : |x - S * y| ≤ η * S := (scale ..).trans_le (by gcongr)
  have key := Draws.fold_near (N := 2 ^ 640) (f := (Cost.Leak.squared · x)) (B := η * S) (by positivity) y0 y1
    (fun k => by rw [c]; exact Cost.Leak.squared_near x hS h y0 y1 B k) 7
  rw [c, show 2 ^ 7 - 1 = 127 from rfl, scale] at key
  unfold power127
  generalize (List.range 7).foldl (fun s k => s * Cost.Leak.squared k x / 2 ^ 640) (2 ^ 640) = s at *
  refine ⟨key.1, le_of_mul_le_mul_right (key.2.trans ?_) S0⟩
  have : (127 : ℝ) ≤ 2⁻¹ ^ 630 * S := by rw [hS]; norm_num
  generalize (2 : ℝ)⁻¹ ^ 630 = d at *
  linarith
theorem fix_near (k : ℕ) (x : ℝ) : |(fix k x : ℝ) / 2 ^ k - x| ≤ 2⁻¹ ^ k := by
  have S0 : (0 : ℝ) < 2 ^ k := by positivity
  have a := Int.floor_le (2 ^ k * x); have b := Int.lt_floor_add_one (2 ^ k * x)
  rw [fix, inv_pow, ← one_div, le_div_iff₀ S0, ← abs_of_pos S0, ← abs_mul, abs_of_pos S0, sub_mul, div_mul_cancel₀ _ S0.ne', abs_le]
  constructor <;> linarith
/-- A cap on tries, in figures. -/
theorem tries_le {a : ℝ≥0∞} {n k : ℕ} (h : (k : ℝ≥0∞) ≤ n * a * .ofReal 1.44) : (1 - a) ^ n ≤ 2⁻¹ ^ k := by
  rcases n.eq_zero_or_pos with rfl | n0
  · obtain rfl : k = 0 := by simpa using h
    simp
  rcases le_total 1 a with l | l
  · rw [tsub_eq_zero_of_le l, zero_pow n0.ne']; exact zero_le
  obtain ⟨r, r0, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ a = .ofReal r :=
    ⟨a.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top l)).symm⟩
  have r1 := ENNReal.ofReal_le_one.1 l
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ r0, ← ENNReal.ofReal_pow (by linarith), ← Draws.ofReal_half]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg r) n).trans ?_)
  rw [← exp_nat_mul, ← exp_log (x := 2⁻¹) (by norm_num), ← exp_nat_mul, log_inv, exp_le_exp]
  have := log_two_lt_d9
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left this.le k0]

end Glaze.Game.Line
