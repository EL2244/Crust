import Refine.GlazeProof.Statement.Sound
/-! # Digits, bits and small integers in F -/
noncomputable section
namespace Refine.Glaze.Argument
open Finset Classical

theorem cast_inj {a b : ℤ} (h : (a : F) = b) (hs : |a - b| < 16476570255361) : a = b := by
  have hd : ((16476570255361 : ℕ) : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub a b Moulin.P).1 h
  have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_sub_comm]; exact_mod_cast hs)
  omega
theorem minAbs_cast {n : ℤ} (h : |n| < 2 ^ 42) : (n : F).valMinAbs = n := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_, ?_⟩
  · show -((16476570255361 : ℕ) : ℤ) < _
    omega
  · show _ ≤ ((16476570255361 : ℕ) : ℤ)
    omega
theorem digit_small {x : F} (h : isDigit x = 0) : |x.valMinAbs| ≤ 4 := by
  have e : isDigit x = x * (x - 1) * (x + 1) * (x - 2) * (x + 2) * (x - 3) * (x + 3) * (x - 4) * (x + 4) := by
    unfold isDigit; ring
  have key : ∀ d : ℤ, |d| ≤ 4 → x = d → |x.valMinAbs| ≤ 4 := fun d hd hx => by
    rw [hx, minAbs_cast (by omega)]; exact hd
  rw [e] at h
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at h
  rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  · exact key 0 (by decide) (by simpa using h)
  · exact key 1 (by decide) (by simpa using h)
  · exact key (-1) (by decide) (by simpa using h)
  · exact key 2 (by decide) (by simpa using h)
  · exact key (-2) (by decide) (by simpa using h)
  · exact key 3 (by decide) (by simpa using h)
  · exact key (-3) (by decide) (by simpa using h)
  · exact key 4 (by decide) (by simpa using h)
  · exact key (-4) (by decide) (by simpa using h)
theorem digit_of_small {d : ℤ} (h : |d| ≤ 4) : isDigit (d : F) = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  interval_cases d <;> simp [isDigit]

theorem two_half (m : ℕ) : 2 * half m = 9 ^ m - 1 := by
  have : (2 : ℤ) ∣ 9 ^ m - 1 := by simpa using Dvd.dvd.trans (by norm_num : (2 : ℤ) ∣ 9 - 1) (sub_dvd_pow_sub_pow (9 : ℤ) 1 m)
  unfold half; omega
theorem digits_le (d : ℕ → ℤ) (m : ℕ) (h : ∀ k < m, |d k| ≤ 4) : |∑ k ∈ range m, 9 ^ k * d k| ≤ half m := by
  induction m with
  | zero => simp [half]
  | succ m ih =>
    have h1 := ih fun k hk => h k (by omega)
    have h2 : |9 ^ m * d m| ≤ 9 ^ m * 4 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (h m (by omega)) (by positivity)
    have h3 := two_half m
    have h4 := two_half (m + 1)
    rw [sum_range_succ]
    refine (abs_add_le _ _).trans ?_
    rw [pow_succ] at h4
    omega

/-- The integer that m digits of a block hold. -/
def num (w : Place → F) (block : ℕ → Place) (i m : ℕ) : ℤ := ∑ k ∈ range m, 9 ^ k * (w (block (i + k))).valMinAbs
@[simp] theorem one_plain (w : Place → F) (p : Place) : Reading.one ⟨1, w⟩ p = w p := by simp [Reading.one]
@[simp] theorem two_plain (w : Place → F) (p q : Place) : Reading.two ⟨1, w⟩ p q = w p * w q := by simp [Reading.two]
theorem digits_plain (w : Place → F) (block : ℕ → Place) (i m : ℕ) :
    Reading.digits ⟨1, w⟩ block i m = (num w block i m : F) := by
  simp [Reading.digits, num]
theorem a_plain (w : Place → F) (t : ℕ) : Reading.a ⟨1, w⟩ t = (dirOf w t : F) := by simp [Reading.a, dirOf]
theorem num_le {w : Place → F} {block : ℕ → Place} {i m : ℕ} (h : ∀ k < m, isDigit (w (block (i + k))) = 0) :
    |num w block i m| ≤ half m := digits_le _ m fun k hk => digit_small (h k hk)

theorem one_hot' {K : Type} [Field K] (hK : ∀ n : ℕ, n ≤ 32 → (n : K) = 1 → n = 1) {b : ℕ → K}
    (hb : ∀ t < 32, b t * (b t - 1) = 0) (hs : ∑ t ∈ range 32, b t = 1) :
    ∃ t0 < 32, ∀ t < 32, b t = if t = t0 then 1 else 0 := by
  have bit : ∀ t < 32, b t ≠ 1 → b t = 0 := fun t ht h1 =>
    (mul_eq_zero.1 (hb t ht)).resolve_right fun h => h1 (sub_eq_zero.1 h)
  have e : (((range 32).filter fun t => b t = 1).card : K) = 1 := by
    rw [card_filter, Nat.cast_sum, ← hs]
    refine sum_congr rfl fun t ht => ?_
    rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, hs]
    split_ifs with h
    · exact h.symm
    · exact (bit t (mem_range.1 ht) h).symm
  obtain ⟨t0, h0⟩ := card_eq_one.1 (hK _ ((card_filter_le _ _).trans (by simp)) e)
  have m0 : t0 ∈ (range 32).filter fun t => b t = 1 := h0 ▸ mem_singleton_self t0
  refine ⟨t0, mem_range.1 (mem_filter.1 m0).1, fun t ht => ?_⟩
  split_ifs with h
  · exact h ▸ (mem_filter.1 m0).2
  · exact bit t ht fun h1 => h (mem_singleton.1 (h0 ▸ mem_filter.2 ⟨mem_range.2 ht, h1⟩))
/-- Bits that sum to one are zero but at one place. -/
theorem one_hot {b : ℕ → F} (hb : ∀ t < 32, b t * (b t - 1) = 0) (hs : ∑ t ∈ range 32, b t = 1) :
    ∃ t0 < 32, ∀ t < 32, b t = if t = t0 then 1 else 0 := by
  refine one_hot' (fun n hn e => ?_) hb hs
  have := cast_inj (a := n) (b := 1) (by simpa using e) (by rw [abs_lt]; constructor <;> omega)
  omega
theorem sum_hot {b : ℕ → F} {t0 n : ℕ} (h : ∀ t < 32, b t = if t = t0 then 1 else 0) (hn : n ≤ 32) (x : ℕ → F) :
    ∑ t ∈ range n, x t * b t = if t0 < n then x t0 else 0 := by
  rw [sum_congr rfl fun t ht => by rw [h t ((mem_range.1 ht).trans_le hn), mul_ite, mul_one, mul_zero]]
  simp

/-- The constraints, one by one, on the entries of w. -/
structure Eqs (s : Input) (w : Place → F) : Prop where
  aDigit : ∀ k < 4, ∀ t < 257, isDigit (w (aDigit k t)) = 0
  keyDigit : ∀ i < 386, isDigit (w (keyDigit i)) = 0
  digit : ∀ i < 59, isDigit (w (digit i)) = 0
  bitJ : ∀ t < 32, w (hotJ t) * (w (hotJ t) - 1) = 0
  bitJ' : ∀ t < 32, w (hotJ' t) * (w (hotJ' t) - 1) = 0
  off : ∀ u < 32, w (hotH u) * (1 - w (hotJ' u)) = 0
  key0 : w (key 0) = num w Argument.keyDigit 0 5
  key : ∀ t < 128, t ≠ 0 → w (key t) = num w Argument.keyDigit (5 + 3 * (t - 1)) 3
  norm : ((∑ t ∈ range 257, dirOf w t ^ 2 + num w Argument.digit 0 8 : ℤ) : F) = (4101 ^ 2 - half 8 : ℤ)
  sumJ : ∑ t ∈ range 32, w (hotJ t) = 1
  indexJ : ∑ t ∈ range 32, ((t + 32 - s.shifts.getD 0 0) % 32 : ℕ) * w (hotJ t) = w (tail 0)
  sumJ' : ∑ t ∈ range 32, w (hotJ' t) = 1
  indexJ' : ∑ t ∈ range 32, ((t + 32 - s.shifts.getD 1 0) % 32 : ℕ) * w (hotJ' t) = w (tail 1)
  sumH : ∑ u ∈ range 32, w (hotH u) = w (hotJ 31)
  low : w (vecK 257) - Reading.shellEnd ⟨1, w⟩ s.low - num w Argument.digit 8 4 = half 4
  high : Reading.shellEnd ⟨1, w⟩ s.high - w (vecK 257) - num w Argument.digit 12 4 = half 4
  product : ∀ t < 256, w (vecK t) = productOf s w t
  varsigma : w (vecK 256) - num w Argument.digit 16 6 = half 6
  padLow : -∑ t ∈ range 257, w (vecK t) * w (vecK t) - num w Argument.digit 22 6 = (half 6 - s.b ^ 2 : ℤ)
  padHigh : ∑ t ∈ range 257, w (vecK t) * w (vecK t) + 2 * w (vecK 256) - num w Argument.digit 28 6 = (half 6 + s.b ^ 2 : ℤ)
  rotated : ∀ t < 257, w (vecF t) = rotate s (dirOf w) t
  cut : ∑ t ∈ range 257, w (vecK t) * w (vecF t) - 9 ^ 6 * w (vecF 257) - num w Argument.digit 42 6 = 0
  top : w (vecF 257) = num w Argument.digit 34 8
  score : s.m0 * (w (vecK 257) * w (vecF 257)) - w (tail 2) - num w Argument.digit 48 10 - 99514690 * w (Argument.digit 58) =
    -s.sent - s.halfB2
  link : ∀ j < 4, w (tail (3 + j)) + s.lambda.getD j 0 * w (tail 2) = s.links.getD j 0

theorem norm_plain (w : Place → F) : ∑ t ∈ range 257, ∑ k ∈ range 4, ∑ k' ∈ range 4,
    (9 : F) ^ (k + k') * (w (aDigit k t) * w (aDigit k' t)) = ((∑ t ∈ range 257, dirOf w t ^ 2 : ℤ) : F) := by
  push_cast
  refine sum_congr rfl fun t _ => ?_
  rw [← a_plain, Reading.a, sq, sum_mul_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun k' _ => ?_
  simp only [one_plain]; ring

theorem meets_iff (s : Input) (w : Place → F) : Meets s w ↔
    ((∀ r, r < 68 ∨ 77 ≤ r ∧ r < 106 → ∀ c < 16, isDigit (w (r, c)) = 0) ∧
     (∀ r, 106 ≤ r ∧ r < 110 → ∀ c < 16, w (r, c) * (w (r, c) - 1) = 0) ∧
     ∀ r < 2, ∀ c < 16, w (110 + r, c) * (1 - w (108 + r, c)) = 0) ∧ ∀ g ∈ globals s, g.form ⟨1, w⟩ = g.target := by
  refine and_congr_left' ?_
  simp only [parallels, List.forall_mem_append, List.forall_mem_map, List.mem_range'_1, List.mem_range, and_assoc]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨fun r hr => ?_, fun r hr => h4 r (by omega), h5⟩
    by_cases a : r < 68
    · exact h1 r (by omega)
    · by_cases b : r < 102
      · exact h2 r (by omega)
      · exact h3 r (by omega)
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun r hr => h1 r (by omega), fun r hr => h1 r (by omega), fun r hr => h1 r (by omega),
      fun r hr => h2 r (by omega), h3⟩

theorem eqs_of {s : Input} {w : Place → F} (h : Meets s w) : Eqs s w := by
  obtain ⟨⟨hd, hb, ho⟩, hg⟩ := (meets_iff s w).1 h
  simp only [globals, List.forall_mem_append, List.forall_mem_map, List.forall_mem_cons, List.mem_range, List.not_mem_nil,
    false_imp_iff, implies_true, and_true, one_plain, two_plain, digits_plain, a_plain, Reading.kk, norm_plain] at hg
  obtain ⟨⟨⟨⟨⟨⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩, g10⟩, g11, g12, g13⟩, g14⟩, g15, g16, g17⟩, g18⟩ := hg
  refine ⟨fun k hk t ht => hd _ (by omega) _ (Nat.mod_lt _ (by decide)),
    fun i hi => hd _ (by omega) _ (Nat.mod_lt _ (by decide)), fun i hi => hd _ (by omega) _ (Nat.mod_lt _ (by decide)),
    fun i hi => hb _ (by omega) _ (Nat.mod_lt _ (by decide)), fun i hi => hb _ (by omega) _ (Nat.mod_lt _ (by decide)),
    fun i hi => ho (i / 16) (by omega) _ (Nat.mod_lt _ (by decide)), ?_, fun t ht h0 => ?_, ?_, g3, sub_eq_zero.1 g4, g5,
    sub_eq_zero.1 g6, sub_eq_zero.1 g7, g8, g9, fun t ht => ?_, g11, g12, g13, fun t ht => ?_, g15, sub_eq_zero.1 g16, g17, g18⟩
  · simpa [sub_eq_zero] using g1 0 (by decide)
  · simpa [sub_eq_zero, h0] using g1 t ht
  · rw [← g2]; push_cast; rfl
  · rw [sub_eq_zero.1 (g10 t ht)]; simp [productOf, kappaOf]
  · rw [sub_eq_zero.1 (g14 t ht)]; simp [rotate]

end Refine.Glaze.Argument
