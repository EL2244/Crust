import Refine.Glaze.Proof.Rotation.Loops
/-! # Bounds on the normal values of the rotation -/
noncomputable section
namespace Refine.Glaze.Rotation
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar glaze Classical Finset
open Common (Bytes)
open Mldsa (Gives read)

theorem mul_abs {a b B : ℤ} (ha : |a| ≤ B) (hb0 : 0 ≤ b) (hb : b ≤ 2 ^ 48) : |mul a b| ≤ B := by
  refine roundedUp_abs (by norm_num) ?_
  rw [abs_mul, abs_of_nonneg hb0]
  exact mul_le_mul ha hb hb0 ((abs_nonneg a).trans ha)
theorem mul_mono {a b a' b' : ℤ} (h0 : 0 ≤ a) (h1 : a ≤ a') (h2 : 0 ≤ b) (h3 : b ≤ b') : 0 ≤ mul a b ∧ mul a b ≤ mul a' b' := by
  have := mul_le_mul h1 h3 h2 (h0.trans h1)
  have := mul_nonneg h0 h2
  unfold mul roundedUp
  constructor <;> omega
theorem tdiv_abs {a d B : ℤ} (hd : 2 ≤ d) (ha : |a| ≤ B) : 2 * |a.tdiv d| ≤ B := by
  have h : |a.tdiv d| = |a| / d := by
    have e : (a.tdiv d).natAbs = a.natAbs / d.natAbs := Int.natAbs_tdiv a d
    rw [← Int.natCast_natAbs, e, Int.natCast_div, Int.natCast_natAbs, Int.natCast_natAbs, abs_of_nonneg (by omega : 0 ≤ d)]
  have := Int.ediv_mul_le |a| (show d ≠ 0 by omega)
  have : 0 ≤ |a| / d := Int.ediv_nonneg (abs_nonneg a) (by omega)
  rw [h]; nlinarith

/-- The series of lnf after n terms. -/
def series (t : ℤ) (n : ℕ) : ℤ × ℤ :=
  (List.range n).foldl (fun (p : ℤ × ℤ) (i : ℕ) => (p.1 + p.2.tdiv (2 * i + 1), mul p.2 (mul t t))) (0, t)
theorem series_succ (t : ℤ) (n : ℕ) : series t (n + 1) =
    ((series t n).1 + (series t n).2.tdiv (2 * n + 1), mul (series t n).2 (mul t t)) := by
  simp [series, List.range_succ]
theorem series_mono {t T : ℤ} (h0 : 0 ≤ t) (h : t ≤ T) (n : ℕ) : 0 ≤ (series t n).1 ∧ (series t n).1 ≤ (series T n).1 ∧
    0 ≤ (series t n).2 ∧ (series t n).2 ≤ (series T n).2 := by
  induction n with
  | zero => exact ⟨le_rfl, le_rfl, h0, h⟩
  | succ n ih =>
    obtain ⟨a, b, c, d⟩ := ih
    have m := mul_mono h0 h h0 h
    have m' := mul_mono c d m.1 m.2
    have p : (0 : ℤ) < 2 * n + 1 := by positivity
    rw [series_succ, series_succ]
    dsimp only
    rw [Int.tdiv_eq_ediv_of_nonneg c, Int.tdiv_eq_ediv_of_nonneg (c.trans d)]
    have := Int.ediv_le_ediv p d
    have := Int.ediv_nonneg c p.le
    exact ⟨by omega, by omega, m'.1, m'.2⟩
theorem series_top : 2 * (series 93824992236885 16).1 ≤ 195103586505167 := by decide +kernel
theorem series_small {t : ℤ} (h0 : 0 ≤ t) (h : t ≤ 2 ^ 48) (n : ℕ) :
    (series t n).1 ≤ n * 2 ^ 48 ∧ (series t n).2 ≤ 2 ^ 48 := by
  induction n with
  | zero => exact ⟨le_rfl, h⟩
  | succ n ih =>
    obtain ⟨-, -, c, -⟩ := series_mono h0 le_rfl n
    have m := mul_mono h0 h h0 h
    have m2 : mul t t ≤ 2 ^ 48 := m.2.trans (by decide)
    have := mul_abs (a := (series t n).2) (B := 2 ^ 48) (by rw [abs_of_nonneg c]; exact ih.2) m.1 m2
    rw [series_succ]
    dsimp only
    rw [Int.tdiv_eq_ediv_of_nonneg c]
    have := Int.ediv_le_self (2 * (n : ℤ) + 1) c
    exact ⟨by push_cast; omega, (le_abs_self _).trans ‹_›⟩

/-- The mantissa and the argument of the series. -/
def mant (x : ℕ) : ℤ := x * 2 ^ 48 / 2 ^ Nat.log 2 x
def arg (x : ℕ) : ℤ := (mant x - 2 ^ 48) * 2 ^ 48 / (mant x + 2 ^ 48)
theorem lnf_eq (x : ℕ) : lnf x = 2 * (series (arg x) 16).1 + (Nat.log 2 x - 64) * 195103586505167 := rfl
theorem mant_range {x : ℕ} (h : 0 < x) : 2 ^ 48 ≤ mant x ∧ mant x < 2 ^ 49 := by
  have h1 : ((2 : ℤ) ^ Nat.log 2 x) ≤ x := by exact_mod_cast Nat.pow_log_le_self 2 h.ne'
  have h2 : (x : ℤ) < 2 ^ Nat.log 2 x * 2 := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x
  have p : (0 : ℤ) < 2 ^ Nat.log 2 x := by positivity
  unfold mant
  constructor
  · rw [Int.le_ediv_iff_mul_le p]; nlinarith
  · rw [Int.ediv_lt_iff_lt_mul p]; nlinarith
theorem arg_range {x : ℕ} (h : 0 < x) : 0 ≤ arg x ∧ arg x ≤ 93824992236885 := by
  obtain ⟨h1, h2⟩ := mant_range h
  unfold arg
  constructor
  · exact Int.ediv_nonneg (by nlinarith) (by omega)
  · rw [← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul (by omega)]; omega
theorem log_range {x : ℕ} (h1 : 2 ^ 28 ≤ x) (h2 : x ≤ 2 ^ 64) : 28 ≤ Nat.log 2 x ∧ (Nat.log 2 x ≤ 63 ∨ x = 2 ^ 64) := by
  refine ⟨(Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 h1, ?_⟩
  rcases h2.lt_or_eq with h | h
  · exact .inl (Nat.lt_succ_iff.1 ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).2 h))
  · exact .inr h
theorem lnf_range {x : ℕ} (h1 : 2 ^ 28 ≤ x) (h2 : x ≤ 2 ^ 64) : -36 * 195103586505167 ≤ lnf x ∧ lnf x ≤ 0 := by
  obtain ⟨a, b⟩ := arg_range (x := x) (by omega)
  obtain ⟨c, d, -⟩ := series_mono a b 16
  obtain ⟨e, f⟩ := log_range h1 h2
  have := series_top
  rcases f with f | rfl
  · rw [lnf_eq]; constructor <;> omega
  · decide +kernel

/-- The sums of cos and sin stay within 2 and the terms within 1. -/
def Within (p : ℤ × ℤ × ℤ × ℤ) : Prop := |p.1| + |p.2.2.1| ≤ 2 ^ 49 ∧ |p.2.1| + |p.2.2.2| ≤ 2 ^ 49 ∧ |p.2.2.1| ≤ 2 ^ 48 ∧ |p.2.2.2| ≤ 2 ^ 48
theorem Within.terms {p} (h : Within p) {a2 : ℤ} (h0 : 0 ≤ a2) (h1 : a2 ≤ 2 ^ 48) {j : ℕ} (hj : 1 ≤ j) : Within (terms a2 p j) := by
  obtain ⟨a, b, c, d⟩ := h
  have j1 : (1 : ℤ) ≤ j := by exact_mod_cast hj
  have u := tdiv_abs (a := -mul p.2.2.1 a2) (d := (2 * j - 1) * (2 * j)) (B := |p.2.2.1|) (by nlinarith)
    (by rw [abs_neg]; exact mul_abs le_rfl h0 h1)
  have v := tdiv_abs (a := -mul p.2.2.2 a2) (d := 2 * j * (2 * j + 1)) (B := |p.2.2.2|) (by nlinarith)
    (by rw [abs_neg]; exact mul_abs le_rfl h0 h1)
  unfold Rotation.terms Within
  dsimp only
  generalize (-mul p.2.2.1 a2).tdiv _ = x at u ⊢
  generalize (-mul p.2.2.2 a2).tdiv _ = y at v ⊢
  have := abs_add_le p.1 x
  have := abs_add_le p.2.1 y
  have := abs_nonneg x
  have := abs_nonneg y
  omega
/-- The series of cos and sin after the terms 1 to n. -/
def waves (a : ℤ) (n : ℕ) : ℤ × ℤ × ℤ × ℤ := (List.range' 1 n).foldl (terms (mul a a)) (2 ^ 48, a, 2 ^ 48, a)
theorem waves_succ (a : ℤ) (n : ℕ) : waves a (n + 1) = terms (mul a a) (waves a n) (n + 1) := by
  simp [waves, List.range'_concat, Nat.add_comm]
theorem square_range {a : ℤ} (h0 : 0 ≤ a) (h : a ≤ 2 ^ 48) : 0 ≤ mul a a ∧ mul a a ≤ 2 ^ 48 :=
  ⟨(mul_mono h0 h h0 h).1, (mul_mono h0 h h0 h).2.trans (by decide)⟩
theorem waves_within {a : ℤ} (h0 : 0 ≤ a) (h : a ≤ 2 ^ 48) (n : ℕ) : Within (waves a n) := by
  induction n with
  | zero => simp only [waves, Within, List.range'_zero, List.foldl_nil, abs_of_nonneg h0]; norm_num; omega
  | succ n ih => rw [waves_succ]; exact ih.terms (square_range h0 h).1 (square_range h0 h).2 (by omega)
/-- The angle in its eighth of the circle. -/
def angle (v : ℕ) : ℤ := mul (if v / 2 ^ 45 % 2 = 1 then 2 ^ 45 - v % 2 ^ 45 else v % 2 ^ 45) 1768559438007110
theorem angle_range (v : ℕ) : 0 ≤ angle v ∧ angle v ≤ 2 ^ 48 := by
  have : ∀ w : ℤ, 0 ≤ w → w ≤ 2 ^ 45 → 0 ≤ mul w 1768559438007110 ∧ mul w 1768559438007110 ≤ 2 ^ 48 := fun w a b =>
    ⟨(mul_mono a b (by norm_num) le_rfl).1, (mul_mono a b (by norm_num) le_rfl).2.trans (by decide)⟩
  unfold angle
  split <;> exact this _ (by omega) (by omega)
theorem cossin_le (v : ℕ) : |(cossin v).1| ≤ 2 ^ 49 ∧ |(cossin v).2| ≤ 2 ^ 49 := by
  obtain ⟨a, b, -⟩ := waves_within (angle_range v).1 (angle_range v).2 8
  have c := abs_nonneg (waves (angle v) 8).2.2.1
  have d := abs_nonneg (waves (angle v) 8).2.2.2
  have e : cossin v = (let (c, s) := if v / 2 ^ 45 % 2 = 1 then ((waves (angle v) 8).2.1, (waves (angle v) 8).1)
      else ((waves (angle v) 8).1, (waves (angle v) 8).2.1)
    match v / 2 ^ 45 / 2 with | 0 => (c, s) | 1 => (-s, c) | 2 => (-c, -s) | _ => (s, -c)) := rfl
  rw [e]
  split_ifs <;> dsimp only <;> split <;> simp only [abs_neg] <;> constructor <;> omega
/-- The radius of the method of Box and Muller. -/
def radius (x : ℕ) : ℤ := Nat.sqrt ((-2 * lnf (x + 1)).toNat * 2 ^ 48)
theorem radius_le {x : ℕ} (h1 : 2 ^ 28 ≤ x) (h2 : x < 2 ^ 64) : 0 ≤ radius x ∧ radius x ≤ 29 * 2 ^ 46 := by
  obtain ⟨a, b⟩ := lnf_range (x := x + 1) (by omega) (by omega)
  refine ⟨by unfold radius; positivity, ?_⟩
  have : Nat.sqrt ((-2 * lnf (x + 1)).toNat * 2 ^ 48) < 29 * 2 ^ 46 + 1 := by rw [Nat.sqrt_lt']; omega
  unfold radius; omega
theorem box_le {x : ℕ} (y : ℕ) (h1 : 2 ^ 28 ≤ x) (h2 : x < 2 ^ 64) : |(box x y).1| ≤ 29 * 2 ^ 47 ∧ |(box x y).2| ≤ 29 * 2 ^ 47 := by
  obtain ⟨a, b⟩ := radius_le h1 h2
  have key : ∀ c : ℤ, |c| ≤ 2 ^ 49 → |mul (radius x) c| ≤ 29 * 2 ^ 47 := fun c hc => by
    refine roundedUp_abs (by norm_num) ?_
    rw [abs_mul, abs_of_nonneg a]
    exact (mul_le_mul b hc (abs_nonneg c) (by norm_num)).trans (by norm_num)
  exact ⟨key _ (cossin_le _).1, key _ (cossin_le _).2⟩
theorem pair_le {f i p} (h : pair f i = some p) : |p.1.1| ≤ 29 * 2 ^ 47 ∧ |p.1.2| ≤ 29 * 2 ^ 47 := by
  obtain ⟨j, e, -⟩ := firstKept_mem h
  split at e
  · rename_i c
    rw [← Option.some.inj e]
    refine box_le _ c ((number_lt _).trans_le ?_)
    simp [Mldsa.read]
  · cases e

end Refine.Glaze.Rotation
