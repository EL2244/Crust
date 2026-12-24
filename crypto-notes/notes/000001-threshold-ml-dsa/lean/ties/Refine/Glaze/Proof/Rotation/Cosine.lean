import Refine.Glaze.Statement.Parts.Rotation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
/-! # The error of the program for cos and sin

The proof is that of Pingo.Scores.Proof.Twist.Pair, on the text of this tie, so that it imports no game. -/
noncomputable section
namespace Refine.Glaze.Rotation.Cosine
open Real Finset

theorem times_err (a b : ℤ) : |(mul a b : ℝ) - a * b / 2 ^ 48| ≤ 1 / 2 := by
  have h1 := Int.ediv_mul_le (a * b + 2 ^ 47) (b := 2 ^ 48) (by norm_num)
  have h2 := Int.lt_ediv_add_one_mul_self (a * b + 2 ^ 47) (b := 2 ^ 48) (by norm_num)
  have h1' := (Int.cast_le (R := ℝ)).2 h1
  have h2' := (Int.cast_lt (R := ℝ)).2 h2
  rw [mul, roundedUp]
  generalize (a * b + 2 ^ 47) / 2 ^ 48 = z at *
  push_cast at h1' h2'
  rw [abs_le]; constructor <;> linarith

theorem tdiv_err (a b : ℤ) (hb : 0 < b) : |(a.tdiv b : ℝ) - a / b| ≤ 1 := by
  have h := Int.mul_tdiv_add_tmod a b
  have h1 := Int.tmod_lt_of_pos a hb
  have h2 := Int.lt_tmod_of_pos a hb
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have e : (a : ℝ) = b * a.tdiv b + a.tmod b := by exact_mod_cast h.symm
  have h1' : (a.tmod b : ℝ) < b := by exact_mod_cast h1
  have h2' : -(b : ℝ) < a.tmod b := by exact_mod_cast h2
  generalize a.tdiv b = z at *
  rw [show (z : ℝ) - a / b = -(a.tmod b) / b by rw [e]; field_simp; ring, abs_div, abs_of_pos b0, div_le_one b0, abs_le]
  constructor <;> linarith

/-- The loop of `cossin`. -/
def csLoop (a : ℤ) (n : ℕ) : ℤ × ℤ × ℤ × ℤ := (List.range' 1 n).foldl (terms (mul a a)) (2 ^ 48, a, 2 ^ 48, a)

theorem term_err {a z d : ℤ} {α X : ℝ} (ha : (a : ℝ) = 2 ^ 48 * α) (α0 : 0 ≤ α) (α1 : α ≤ 0.786) (hd : 2 ≤ d) (hX : |X| ≤ 1)
    (h : |(z : ℝ) - 2 ^ 48 * X| ≤ 2.2) : |((-mul z (mul a a)).tdiv d : ℝ) - 2 ^ 48 * (-X * α ^ 2 / d)| ≤ 2.2 := by
  have t := abs_le.1 (tdiv_err (-mul z (mul a a)) d (by omega))
  have f := abs_le.1 (times_err z (mul a a))
  have g := abs_le.1 (times_err a a)
  rw [ha] at g
  have d2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  push_cast at t
  generalize (mul z (mul a a) : ℝ) = w at *
  generalize (mul a a : ℝ) = v at *
  obtain ⟨η, hη⟩ : ∃ η, v = 2 ^ 48 * α ^ 2 + η := ⟨v - 2 ^ 48 * α ^ 2, by ring⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ, (z : ℝ) = 2 ^ 48 * X + ζ := ⟨z - 2 ^ 48 * X, by ring⟩
  have η1 : |η| ≤ 1 / 2 := abs_le.2 ⟨by nlinarith [g.1], by nlinarith [g.2]⟩
  have ζ1 : |ζ| ≤ 2.2 := by rwa [hζ, add_sub_cancel_left] at h
  have α2 : α ^ 2 ≤ 0.62 := by nlinarith
  have k : (z : ℝ) * v / 2 ^ 48 - 2 ^ 48 * (X * α ^ 2) = X * η + ζ * α ^ 2 + ζ * η / 2 ^ 48 := by rw [hη, hζ]; ring
  have k1 : |X * η| ≤ 1 * (1 / 2) := by rw [abs_mul]; gcongr
  have k2 : |ζ * α ^ 2| ≤ 2.2 * 0.62 := by rw [abs_mul, abs_of_nonneg (sq_nonneg α)]; gcongr
  have k3 : |ζ * η / 2 ^ 48| ≤ 2.2 * (1 / 2) / 2 ^ 48 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]; gcongr
  have q : |w - 2 ^ 48 * (X * α ^ 2)| ≤ 2.4 := by
    rw [abs_le] at k1 k2 k3 ⊢
    constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, f.1, f.2]
  have r : |-w / d - 2 ^ 48 * (-X * α ^ 2 / d)| ≤ 1.2 := by
    rw [show -w / d - 2 ^ 48 * (-X * α ^ 2 / d) = -(w - 2 ^ 48 * (X * α ^ 2)) / d by ring, abs_div, abs_neg,
      abs_of_pos (by linarith : (0 : ℝ) < d), div_le_iff₀ (by linarith)]
    linarith
  rw [abs_le] at r ⊢
  constructor <;> linarith [r.1, r.2, t.1, t.2]

/-- The terms of the two series. -/
def cosTerm (α : ℝ) (j : ℕ) : ℝ := (-1) ^ j * α ^ (2 * j) / (2 * j).factorial
def sinTerm (α : ℝ) (j : ℕ) : ℝ := (-1) ^ j * α ^ (2 * j + 1) / (2 * j + 1).factorial

theorem term_le {α : ℝ} (α0 : 0 ≤ α) (α1 : α ≤ 1) (j k : ℕ) : |(-1) ^ j * α ^ k / (k.factorial : ℝ)| ≤ 1 := by
  have f : (1 : ℝ) ≤ k.factorial := by exact_mod_cast k.factorial_pos
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity),
    abs_of_pos (by linarith), div_le_one (by linarith)]
  exact (pow_le_one₀ α0 α1).trans f

theorem csLoop_err {a : ℤ} {α : ℝ} (ha : (a : ℝ) = 2 ^ 48 * α) (α0 : 0 ≤ α) (α1 : α ≤ 0.786) (n : ℕ) :
    |((csLoop a n).1 : ℝ) - 2 ^ 48 * ∑ j ∈ range (n + 1), cosTerm α j| ≤ 2.2 * (n : ℝ) ∧
      |((csLoop a n).2.1 : ℝ) - 2 ^ 48 * ∑ j ∈ range (n + 1), sinTerm α j| ≤ 2.2 * (n : ℝ) ∧
      |((csLoop a n).2.2.1 : ℝ) - 2 ^ 48 * cosTerm α n| ≤ 2.2 ∧ |((csLoop a n).2.2.2 : ℝ) - 2 ^ 48 * sinTerm α n| ≤ 2.2 := by
  induction n with
  | zero => simp [csLoop, cosTerm, sinTerm, ha]; norm_num
  | succ n ih =>
    obtain ⟨a1, a2, a3, a4⟩ := ih
    have e : csLoop a (n + 1) =
        let tc := (-mul (csLoop a n).2.2.1 (mul a a)).tdiv ((2 * (1 + n : ℕ) - 1) * (2 * (1 + n : ℕ)))
        let ts := (-mul (csLoop a n).2.2.2 (mul a a)).tdiv (2 * (1 + n : ℕ) * (2 * (1 + n : ℕ) + 1))
        ((csLoop a n).1 + tc, (csLoop a n).2.1 + ts, tc, ts) := by
      rw [csLoop, List.range'_1_concat, List.foldl_append]; rfl
    have b3 := term_err (d := (2 * (1 + n : ℕ) - 1) * (2 * (1 + n : ℕ))) ha α0 α1 (by push_cast; nlinarith)
      (term_le α0 (by linarith) n _) a3
    have b4 := term_err (d := 2 * (1 + n : ℕ) * (2 * (1 + n : ℕ) + 1)) ha α0 α1 (by push_cast; nlinarith)
      (term_le α0 (by linarith) n _) a4
    have c3 : -((-1) ^ n * α ^ (2 * n) / ((2 * n).factorial : ℝ)) * α ^ 2 / ((2 * (1 + n : ℕ) - 1) * (2 * (1 + n : ℕ)) : ℤ) =
        cosTerm α (n + 1) := by
      rw [cosTerm, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      have : (2 * (1 + n) - 1 : ℝ) = 2 * n + 1 := by ring
      push_cast; rw [this]; field_simp; ring
    have c4 : -((-1) ^ n * α ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) * α ^ 2 / (2 * (1 + n : ℕ) * (2 * (1 + n : ℕ) + 1) : ℤ) =
        sinTerm α (n + 1) := by
      rw [sinTerm, show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Nat.factorial_succ (2 * n + 1 + 1), Nat.factorial_succ (2 * n + 1)]
      push_cast; field_simp; ring
    rw [c3] at b3; rw [c4] at b4
    rw [e, sum_range_succ _ (n + 1), sum_range_succ _ (n + 1)]
    refine ⟨?_, ?_, b3, b4⟩
    · rw [abs_le] at a1 b3 ⊢; simp only [Int.cast_add, Nat.cast_add, Nat.cast_one] at b3 ⊢
      constructor <;> linarith [a1.1, a1.2, b3.1, b3.2]
    · rw [abs_le] at a2 b4 ⊢; simp only [Int.cast_add, Nat.cast_add, Nat.cast_one] at b4 ⊢
      constructor <;> linarith [a2.1, a2.2, b4.1, b4.2]

theorem sum_exp (α : ℝ) (n : ℕ) : ∑ m ∈ range (2 * n), (α * Complex.I) ^ m / m.factorial =
    (∑ j ∈ range n, cosTerm α j : ℝ) + (∑ j ∈ range n, sinTerm α j : ℝ) * Complex.I := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ, cosTerm, sinTerm,
      pow_succ (α * Complex.I), mul_pow, pow_mul Complex.I, Complex.I_sq]
    push_cast; ring

theorem series_err {α : ℝ} (α0 : 0 ≤ α) (α1 : α ≤ 0.786) :
    |cos α - ∑ j ∈ range 9, cosTerm α j| ≤ 0.1 / 2 ^ 48 ∧ |sin α - ∑ j ∈ range 9, sinTerm α j| ≤ 0.1 / 2 ^ 48 := by
  have n : ‖(α * Complex.I : ℂ)‖ = α := by simp [abs_of_nonneg α0]
  have b := Complex.exp_bound (x := α * Complex.I) (by rw [n]; linarith) (n := 2 * 9) (by norm_num)
  rw [sum_exp, n] at b
  have c : α ^ (2 * 9) * (((2 * 9 : ℕ).succ : ℝ) * (((2 * 9 : ℕ).factorial : ℝ) * (2 * 9 : ℕ))⁻¹) ≤ 0.1 / 2 ^ 48 := by
    calc _ ≤ 1 * (((2 * 9 : ℕ).succ : ℝ) * (((2 * 9 : ℕ).factorial : ℝ) * (2 * 9 : ℕ))⁻¹) := by
          gcongr; exact pow_le_one₀ α0 (by linarith)
      _ ≤ _ := by norm_num [Nat.factorial]
  have r := (Complex.abs_re_le_norm _).trans (b.trans c)
  have i := (Complex.abs_im_le_norm _).trans (b.trans c)
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
    mul_one, sub_zero, add_zero, zero_add] at r i
  exact ⟨r, i⟩

theorem core_err {w : ℤ} (w0 : 0 ≤ w) (w1 : w ≤ 2 ^ 45) : let r := csLoop (mul w 1768559438007110) 8
    |(r.1 : ℝ) - 2 ^ 48 * cos (2 * π * w / 2 ^ 48)| ≤ 19 ∧ |(r.2.1 : ℝ) - 2 ^ 48 * sin (2 * π * w / 2 ^ 48)| ≤ 19 := by
  intro r
  have w0' : (0 : ℝ) ≤ w := by exact_mod_cast w0
  have w1' : (w : ℝ) ≤ 2 ^ 45 := by exact_mod_cast w1
  have t := abs_le.1 (times_err w 1768559438007110)
  have a0 : (0 : ℝ) ≤ mul w 1768559438007110 := by exact_mod_cast Int.ediv_nonneg (by positivity) (by positivity)
  push_cast at t
  set α : ℝ := mul w 1768559438007110 / 2 ^ 48 with hα
  have p1 := pi_gt_d20; have p2 := pi_lt_d20
  have near : |α - 2 * π * w / 2 ^ 48| ≤ 0.7 / 2 ^ 48 := by
    rw [hα, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (by positivity) <;> nlinarith [t.1, t.2]
  have α0 : 0 ≤ α := by positivity
  have α1 : α ≤ 0.786 := by rw [hα]; linarith [t.2]
  obtain ⟨c, s, -⟩ := csLoop_err (a := mul w 1768559438007110) (α := α) (by rw [hα]; ring) α0 α1 8
  obtain ⟨c', s'⟩ := series_err α0 α1
  have c'' := (abs_cos_sub_cos_le _ _).trans near
  have s'' := (abs_sin_sub_sin_le _ _).trans near
  rw [abs_le] at c s c' s' c'' s''
  norm_num only at c s
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith [c.1, c.2, s.1, s.2, c'.1, c'.2, s'.1, s'.2, c''.1, c''.2, s''.1, s''.2]

theorem cossin_err {v : ℕ} (h : v < 2 ^ 48) : |((cossin v).1 : ℝ) - 2 ^ 48 * cos (2 * π * v / 2 ^ 48)| ≤ 19 ∧
    |((cossin v).2 : ℝ) - 2 ^ 48 * sin (2 * π * v / 2 ^ 48)| ≤ 19 := by
  obtain ⟨o, ρ, hρ, rfl⟩ : ∃ o ρ : ℕ, ρ < 2 ^ 45 ∧ v = 2 ^ 45 * o + ρ :=
    ⟨v / 2 ^ 45, v % 2 ^ 45, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod _ _).symm⟩
  have o8 : o < 8 := by omega
  have d : (2 ^ 45 * o + ρ) / 2 ^ 45 = o := by omega
  have m : ((2 ^ 45 * o + ρ : ℕ) : ℤ) % 2 ^ 45 = ρ := by omega
  obtain ⟨ec, es⟩ := core_err (w := ρ) (by omega) (by omega)
  obtain ⟨oc, os⟩ := core_err (w := 2 ^ 45 - ρ) (by omega) (by omega)
  set E := csLoop (mul ρ 1768559438007110) 8
  set O := csLoop (mul (2 ^ 45 - ρ) 1768559438007110) 8
  set φ : ℝ := 2 * π * (ρ : ℤ) / 2 ^ 48 with hφ
  set ψ : ℝ := 2 * π * ((2 : ℤ) ^ 45 - ρ : ℤ) / 2 ^ 48 with hψ
  have a1 : 2 * π * (2 ^ 45 * o + ρ : ℕ) / 2 ^ 48 = φ + o * (π / 4) := by rw [hφ]; push_cast; ring
  have a2 : 2 * π * (2 ^ 45 * o + ρ : ℕ) / 2 ^ 48 = (o + 1) * (π / 4) - ψ := by rw [hψ]; push_cast; ring
  have neg : ∀ {z : ℤ} {x : ℝ}, |(z : ℝ) - 2 ^ 48 * x| ≤ 19 → |((-z : ℤ) : ℝ) - 2 ^ 48 * -x| ≤ 19 := fun h => by
    rw [← abs_neg]; push_cast; convert h using 2; ring
  have k : cossin (2 ^ 45 * o + ρ) = (let (c, s) := if o % 2 = 1 then (O.2.1, O.1) else (E.1, E.2.1)
      match o / 2 with | 0 => (c, s) | 1 => (-s, c) | 2 => (-c, -s) | _ => (s, -c)) := by
    rw [cossin]; simp only [d, m]
    split_ifs <;> rfl
  rw [k]
  interval_cases o
  · rw [a1, Nat.cast_zero, zero_mul, add_zero]; exact ⟨ec, es⟩
  · rw [a2, show ((1 : ℕ) + 1 : ℝ) * (π / 4) = π / 2 by push_cast; ring, cos_pi_div_two_sub, sin_pi_div_two_sub]; exact ⟨os, oc⟩
  · rw [a1, show ((2 : ℕ) : ℝ) * (π / 4) = π / 2 by push_cast; ring, cos_add_pi_div_two, sin_add_pi_div_two]; exact ⟨neg es, ec⟩
  · rw [a2, show ((3 : ℕ) + 1 : ℝ) * (π / 4) = π by push_cast; ring, cos_pi_sub, sin_pi_sub]; exact ⟨neg oc, os⟩
  · rw [a1, show ((4 : ℕ) : ℝ) * (π / 4) = π by push_cast; ring, cos_add_pi, sin_add_pi]; exact ⟨neg ec, neg es⟩
  · rw [a2, show ((5 : ℕ) + 1 : ℝ) * (π / 4) - ψ = π / 2 - ψ + π by push_cast; ring, cos_add_pi, sin_add_pi, cos_pi_div_two_sub,
      sin_pi_div_two_sub]; exact ⟨neg os, neg oc⟩
  · rw [a1, show φ + ((6 : ℕ) : ℝ) * (π / 4) = φ + π / 2 + π by push_cast; ring, cos_add_pi, sin_add_pi, cos_add_pi_div_two,
      sin_add_pi_div_two, neg_neg]; exact ⟨es, neg ec⟩
  · rw [a2, show ((7 : ℕ) + 1 : ℝ) * (π / 4) = 2 * π by push_cast; ring, cos_two_pi_sub, sin_two_pi_sub]; exact ⟨oc, neg os⟩

end Refine.Glaze.Rotation.Cosine
