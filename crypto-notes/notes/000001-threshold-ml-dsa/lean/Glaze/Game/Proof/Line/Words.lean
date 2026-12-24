import Glaze.Game.Proof.Line.Plan
/-! # The computed words are the words of the reals -/
noncomputable section
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line.Turn
open Common hiding Vec
open Real Classical Heavy Pingo.Scores
open Cost.Leak (expNeg expNeg_near)

theorem floor_near {a b : ℝ} (h : Apart a) (e : |b - a| < 2⁻¹ ^ 450) : ⌊b⌋ = ⌊a⌋ := by
  have l := h ⌊a⌋; have u := h (⌊a⌋ + 1)
  have := Int.floor_le a; have := Int.lt_floor_add_one a
  rw [abs_of_nonneg (by linarith)] at l
  rw [abs_of_nonpos (by push_cast; linarith)] at u
  push_cast at u
  rw [abs_lt] at e
  generalize (2⁻¹ : ℝ) ^ 450 = ε at *
  exact Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩

theorem ediv_near (X : ℤ) (n : ℕ) : |((X / 2 ^ n : ℤ) : ℝ) - X / 2 ^ n| ≤ 1 := by
  have p : (0 : ℤ) < 2 ^ n := by positivity
  have e : (2 : ℝ) ^ n * (X / 2 ^ n : ℤ) + (X % 2 ^ n : ℤ) = X := by exact_mod_cast Int.mul_ediv_add_emod X (2 ^ n)
  have l : (0 : ℝ) ≤ (X % 2 ^ n : ℤ) := by exact_mod_cast Int.emod_nonneg X p.ne'
  have u : ((X % 2 ^ n : ℤ) : ℝ) < 2 ^ n := by exact_mod_cast Int.emod_lt_of_pos X p
  have q : (0 : ℝ) < 2 ^ n := by positivity
  rw [show ((X / 2 ^ n : ℤ) : ℝ) - X / 2 ^ n = -((X % 2 ^ n : ℤ) / 2 ^ n) by rw [← e]; field_simp; ring, abs_neg,
    abs_of_nonneg (by positivity), div_le_one q]
  exact u.le

theorem cut_near (X : ℤ) (n k : ℕ) : |((X / 2 ^ n : ℤ) : ℝ) / 2 ^ k - X / 2 ^ (n + k)| ≤ 2⁻¹ ^ k := by
  rw [pow_add, ← div_div, ← sub_div, abs_div, abs_of_pos (a := (2 : ℝ) ^ k) (by positivity), inv_pow, ← one_div]
  exact div_le_div_of_nonneg_right (ediv_near X n) (by positivity)

theorem cut_within {d x : ℝ} {X : ℤ} (h : Within d X x) {k : ℕ} (hk : k ≤ P) : |((X / 2 ^ (P - k) : ℤ) : ℝ) / 2 ^ k - x| ≤ 2⁻¹ ^ k + d := by
  have := cut_near X (P - k) k
  rw [Nat.sub_add_cancel hk] at this
  exact (abs_sub_le ..).trans (add_le_add this h)

/-! ## The first word -/
theorem radius_mem {s : ℝ} (s0 : 0 ≤ s) (h : Apart (2 ^ 64 * exp (-s / 2))) : 2⁻¹ ^ 514 ≤ s ∧ s ≤ 729 := by
  have a := h 0; have b := h (2 ^ 64)
  have e0 := exp_pos (-s / 2)
  have e1 : exp (-s / 2) ≤ 1 := exp_le_one_iff.2 (by linarith)
  rw [Int.cast_zero, sub_zero, abs_of_pos (by positivity)] at a
  rw [abs_of_nonpos (by push_cast; linarith)] at b
  push_cast at b
  refine ⟨by linarith [add_one_le_exp (-s / 2)], ?_⟩
  have c : exp (-((514 : ℕ) * log 2)) ≤ exp (-s / 2) := by
    rw [exp_neg, exp_nat_mul, exp_log two_pos]; linarith
  have := exp_le_exp.1 c
  push_cast at this
  linarith [log_two_lt_d9]

theorem exp_neg_sub {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) : |exp (-a) - exp (-b)| ≤ |a - b| := by
  wlog h : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]; exact this b0 a0 (le_of_not_ge h)
  have e : exp (-b) = exp (-a) * exp (-(b - a)) := by rw [← exp_add]; congr 1; ring
  have := add_one_le_exp (-(b - a))
  have := exp_pos (-a)
  have : exp (-a) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have : exp (-(b - a)) ≤ 1 := exp_le_one_iff.2 (by linarith)
  rw [e, abs_of_nonneg (by nlinarith), abs_of_nonpos (by linarith)]
  nlinarith

theorem square_near {a x : ℝ} (h : |a - x| ≤ 2⁻¹ ^ 799) (hx : x ^ 2 ≤ 729) : |a ^ 2 - x ^ 2| ≤ 2⁻¹ ^ 793 := by
  have x1 : |x| ≤ 27 := abs_le_of_sq_le_sq (by linarith) (by norm_num)
  have : |a + x| ≤ 55 := by
    rw [show a + x = a - x + 2 * x by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_two]; linarith
  rw [sq_sub_sq, abs_mul]
  exact (mul_le_mul this h (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem first_near {x y : ℝ} {a b : ℤ} (h : Apart (2 ^ 64 * exp (-(x ^ 2 + y ^ 2) / 2))) (ha : |a / 2 ^ 1024 - x| ≤ 2⁻¹ ^ 799)
    (hb : |b / 2 ^ 1024 - y| ≤ 2⁻¹ ^ 799) : expNeg ((a ^ 2 + b ^ 2) / 2 ^ 1409).toNat / 2 ^ 576 = ⌊2 ^ 64 * exp (-(x ^ 2 + y ^ 2) / 2)⌋₊ := by
  have s := (radius_mem (by positivity) h).2
  have x0 := sq_nonneg x; have y0 := sq_nonneg y
  obtain ⟨a1, a2⟩ := abs_le.1 (square_near ha (by linarith))
  obtain ⟨b1, b2⟩ := abs_le.1 (square_near hb (by linarith))
  obtain ⟨c1, c2⟩ := abs_le.1 (ediv_near (a ^ 2 + b ^ 2) 1409)
  obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (a ^ 2 + b ^ 2) / 2 ^ 1409 by positivity)
  rw [hz] at c1 c2 ⊢
  rw [div_pow] at a1 a2 b1 b2
  push_cast at c1 c2
  rw [Int.toNat_natCast]
  have n : |(z : ℝ) / 2 ^ 640 - (x ^ 2 + y ^ 2) / 2| ≤ 2⁻¹ ^ 639 := abs_le.2 ⟨by linarith, by linarith⟩
  have top : z ≤ 2 ^ 650 := by
    have : (z : ℝ) ≤ 2 ^ 650 := by linarith [(abs_le.1 n).2]
    exact_mod_cast this
  obtain ⟨d1, d2⟩ := abs_le.1 ((expNeg_near z).2 top)
  obtain ⟨e1, e2⟩ := abs_le.1 ((exp_neg_sub (by positivity) (by positivity)).trans n)
  rw [← neg_div 2] at e1 e2
  have f := floor_near (b := expNeg z / (2 ^ 576 : ℕ)) h (by push_cast; exact abs_lt.2 ⟨by linarith, by linarith⟩)
  rw [← Int.floor_toNat, ← f, Int.floor_toNat, Nat.floor_div_eq_div]

/-! ## The second word -/
/-- The point of the circle at the part v of a turn. -/
def circle (v : ℝ) : ℂ := Complex.exp ((2 * π * v : ℝ) * Complex.I)
theorem circle_add (v w : ℝ) : circle (v + w) = circle v * circle w := by
  rw [circle, circle, circle, ← Complex.exp_add]; congr 1; push_cast; ring
theorem norm_circle (v : ℝ) : ‖circle v‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem circle_re (v : ℝ) : (circle v).re = cos (2 * π * v) := Complex.exp_ofReal_mul_I_re _
theorem circle_im (v : ℝ) : (circle v).im = sin (2 * π * v) := Complex.exp_ofReal_mul_I_im _
/-- The point that a pair at 1024 places holds. -/
def spot (s : ℤ × ℤ) : ℂ := ⟨s.1 / 2 ^ 1024, s.2 / 2 ^ 1024⟩

theorem sine_le {w : ℝ} (h0 : 2⁻¹ ^ 514 ≤ w) (h1 : w ≤ 1 / 2 - 2⁻¹ ^ 514) : 2⁻¹ ^ 512 ≤ sin (2 * π * w) := by
  have p := pi_pos
  have key {v : ℝ} (a : 2⁻¹ ^ 514 ≤ v) (b : v ≤ 1 / 4) : 2⁻¹ ^ 512 ≤ sin (2 * π * v) := by
    have v0 : 0 ≤ v := le_trans (by positivity) a
    refine le_trans ?_ (mul_le_sin (by positivity) (by nlinarith))
    rw [show 2 / π * (2 * π * v) = 4 * v by field_simp; ring]; linarith
  rcases le_total w (1 / 4) with c | c
  · exact key h0 c
  · rw [← sin_pi_sub, show π - 2 * π * w = 2 * π * (1 / 2 - w) by ring]; exact key (by linarith) (by linarith)

theorem sine_apart {u : ℝ} (h : Apart (2 ^ 64 * u)) (m : ℤ) {w : ℝ} (e : w = u - m / 2 ^ 64) (lo : -(1 / 2) ≤ w) (hi : w ≤ 1 / 2) :
    (0 ≤ w → 2⁻¹ ^ 512 ≤ sin (2 * π * w)) ∧ (w < 0 → sin (2 * π * w) ≤ -2⁻¹ ^ 512) := by
  have a := h m; have b := h (m + 2 ^ 63); have c := h (m - 2 ^ 63)
  push_cast at b c
  rw [abs_of_nonpos (by linarith)] at b
  rw [abs_of_nonneg (by linarith)] at c
  refine ⟨fun d => ?_, fun d => ?_⟩
  · rw [abs_of_nonneg (by linarith)] at a
    exact sine_le (by linarith) (by linarith)
  · rw [abs_of_nonpos (by linarith)] at a
    have := sine_le (w := -w) (by linarith) (by linarith)
    rw [mul_neg, sin_neg] at this; linarith

/-- One turn of the pair. -/
theorem turn_near (s : ℤ × ℤ) (i : ℕ) {r v ε : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 27) (ε1 : ε ≤ 1) (h : ‖spot s - r * circle v‖ ≤ ε) :
    ‖spot ((s.1 * cosAt i + s.2 * sinAt i) / 2 ^ 1024, (s.2 * cosAt i - s.1 * sinAt i) / 2 ^ 1024) - r * circle (v - 1 / 2 ^ (i + 1))‖ ≤
      ε + 2⁻¹ ^ 1017 := by
  set p := spot ((s.1 * cosAt i + s.2 * sinAt i) / 2 ^ 1024, (s.2 * cosAt i - s.1 * sinAt i) / 2 ^ 1024)
  let ρ := spot (cosAt i, -sinAt i)
  let o := circle (-(1 / 2 ^ (i + 1)))
  have a : ‖p - spot s * ρ‖ ≤ 2⁻¹ ^ 1024 + 2⁻¹ ^ 1024 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
    · refine (le_of_eq ?_).trans (cut_near (s.1 * cosAt i + s.2 * sinAt i) 1024 1024)
      rw [pow_add]; congr 1
      simp only [p, ρ, spot, Complex.sub_re, Complex.mul_re, Int.cast_add, Int.cast_mul, Int.cast_neg]
      generalize (2 : ℝ) ^ 1024 = S; ring
    · refine (le_of_eq ?_).trans (cut_near (s.2 * cosAt i - s.1 * sinAt i) 1024 1024)
      rw [pow_add]; congr 1
      simp only [p, ρ, spot, Complex.sub_im, Complex.mul_im, Int.cast_sub, Int.cast_mul, Int.cast_neg]
      generalize (2 : ℝ) ^ 1024 = S; ring
  have b : ‖ρ - o‖ ≤ 2⁻¹ ^ 1024 + 2⁻¹ ^ 1024 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
    · rw [Complex.sub_re, circle_re, mul_neg, cos_neg, mul_one_div]; exact fix_near 1024 _
    · rw [Complex.sub_im, circle_im, mul_neg, sin_neg, mul_one_div]
      simp only [ρ, spot, Int.cast_neg, neg_div]
      rw [neg_sub_neg, abs_sub_comm]; exact fix_near 1024 _
  have c : ‖spot s‖ ≤ 28 := by
    have := norm_add_le (spot s - r * circle v) (r * circle v)
    rw [sub_add_cancel, norm_mul, norm_circle, Complex.norm_real, Real.norm_of_nonneg r0] at this
    linarith
  rw [sub_eq_add_neg v, circle_add, show p - r * (circle v * o) = p - spot s * ρ + (spot s * (ρ - o) + (spot s - r * circle v) * o) by ring]
  refine (norm_add_le ..).trans ((add_le_add a ((norm_add_le ..).trans (add_le_add ((norm_mul_le ..).trans
    (mul_le_mul c b (norm_nonneg _) (by norm_num))) ((norm_mul_le ..).trans ((mul_le_mul h (norm_circle _).le (norm_nonneg _) ((norm_nonneg _).trans h)).trans (mul_one _).le))))).trans (by linarith))

theorem turnBy_near {x y : ℤ} {r u : ℝ} (r0 : 2⁻¹ ^ 257 ≤ r) (r1 : r ≤ 27) (u0 : 0 ≤ u) (u1 : u < 1) (h : Apart (2 ^ 64 * u))
    (s : ‖spot (x, y) - r * circle u‖ ≤ 2⁻¹ ^ 798) : ∀ i ≤ 64, ((turnBy x y i).2 : ℝ) ≤ 2 ^ i * u ∧ 2 ^ i * u < (turnBy x y i).2 + 1 ∧
      ‖spot (turnBy x y i).1 - r * circle (u - (turnBy x y i).2 / 2 ^ i)‖ ≤ 2⁻¹ ^ 798 + i * 2⁻¹ ^ 1017
  | 0, _ => by simpa [turnBy, u0, u1] using s
  | i + 1, hi => by
    obtain ⟨a, b, c⟩ := turnBy_near r0 r1 u0 u1 h s i (by omega)
    have i1 : (i : ℝ) ≤ 63 := by exact_mod_cast (by omega : i ≤ 63)
    have t := turn_near _ i (le_trans (by positivity) r0) r1 (by nlinarith) c
    rw [turnBy]
    generalize turnBy x y i = z at a b c t ⊢
    obtain ⟨z, W⟩ := z
    simp only [] at a b c t ⊢
    have p : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
    have e : u - W / 2 ^ i - 1 / 2 ^ (i + 1) = u - (2 * W + 1) / 2 ^ (i + 1) := by rw [pow_succ]; field_simp; ring
    rw [e] at t
    obtain ⟨w, hw⟩ : ∃ w, w = u - (2 * W + 1) / 2 ^ (i + 1) := ⟨_, rfl⟩
    have f : 2 ^ i * w = 2 ^ i * u - W - 1 / 2 := by rw [hw, pow_succ]; field_simp; ring
    obtain ⟨up, down⟩ := sine_apart h ((2 * W + 1) * 2 ^ (63 - i)) (w := w) (by
      rw [hw, show (2 : ℝ) ^ 64 = 2 ^ (63 - i) * 2 ^ (i + 1) by rw [← pow_add]; congr 1; omega]; push_cast; field_simp) (by nlinarith) (by nlinarith)
    have g := (Complex.abs_im_le_norm _).trans t
    rw [← hw, Complex.sub_im, Complex.im_ofReal_mul, circle_im] at g
    obtain ⟨g1, g2⟩ := abs_le.1 g
    simp only [spot] at g1 g2
    generalize (z.2 * cosAt i - z.1 * sinAt i) / 2 ^ 1024 = q at t g1 g2 ⊢
    generalize (z.1 * cosAt i + z.2 * sinAt i) / 2 ^ 1024 = q' at t ⊢
    rw [pow_succ (2 : ℝ) i] at t ⊢
    split_ifs with d
    · have q0 : (0 : ℝ) ≤ q / 2 ^ 1024 := by positivity
      have w0 : 0 ≤ w := by_contra fun n => by
        have := mul_le_mul r0 (show 2⁻¹ ^ 512 ≤ -sin (2 * π * w) by linarith [down (not_le.1 n)]) (by positivity) (le_trans (by positivity) r0)
        linarith
      have := mul_nonneg (zero_le_one.trans p) w0
      push_cast
      exact ⟨by linarith, by linarith, by linarith⟩
    · have q0 : (q : ℝ) / 2 ^ 1024 < 0 := div_neg_of_neg_of_pos (by exact_mod_cast not_le.1 d) (by positivity)
      have w0 : w < 0 := by_contra fun n => by
        have := mul_le_mul r0 (up (not_lt.1 n)) (by positivity) (le_trans (by positivity) r0)
        linarith
      have := mul_neg_of_pos_of_neg (zero_lt_one.trans_le p) w0
      push_cast
      refine ⟨by linarith, by linarith, ?_⟩
      rw [show (2 * W : ℝ) / (2 ^ i * 2) = W / 2 ^ i by field_simp]
      have : (0 : ℝ) < 2⁻¹ ^ 1017 := by positivity
      linarith

theorem second_near {x y : ℝ} {a b : ℤ} (h : Apart (2 ^ 64 * (Pairs.back (x, y)).1)) (h' : Apart (2 ^ 64 * (Pairs.back (x, y)).2))
    (ha : |a / 2 ^ 1024 - x| ≤ 2⁻¹ ^ 799) (hb : |b / 2 ^ 1024 - y| ≤ 2⁻¹ ^ 799) : (turnBy a b 64).2 = ⌊2 ^ 64 * (Pairs.back (x, y)).2⌋₊ := by
  obtain ⟨s0, s1⟩ := radius_mem (s := x ^ 2 + y ^ 2) (by positivity) h
  obtain ⟨e1, e2⟩ := Prod.mk.inj (Pairs.normals_back (x, y))
  have r0 : 0 ≤ Twist.ray (Pairs.back (x, y)) := sqrt_nonneg _
  have u0 : 0 ≤ (Pairs.back (x, y)).2 := Int.fract_nonneg _
  have u1 : (Pairs.back (x, y)).2 < 1 := Int.fract_lt_one _
  generalize Twist.ray (Pairs.back (x, y)) = r at *
  generalize (Pairs.back (x, y)).2 = u at *
  have q : x ^ 2 + y ^ 2 = r ^ 2 := by rw [← e1, ← e2]; linear_combination r ^ 2 * cos_sq_add_sin_sq (2 * π * u)
  rw [q] at s0 s1
  obtain ⟨l, m, -⟩ := turnBy_near (x := a) (y := b) (r := r) (le_of_sq_le_sq (le_trans (by norm_num) s0) r0)
    (le_of_sq_le_sq (by linarith) (by norm_num)) u0 u1 h' ((Complex.norm_le_abs_re_add_abs_im _).trans (by
      rw [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, circle_re, circle_im, e1, e2]
      exact (add_le_add ha hb).trans (by norm_num))) 64 le_rfl
  exact ((Nat.floor_eq_iff (mul_nonneg (pow_pos two_pos _).le u0)).2 ⟨l, m⟩).symm

theorem _root_.Glaze.Game.Line.wordsNear : WordsNear := fun Y y h hY => funext fun j => by
  have near (k) : |((Y k / 2 ^ (P - 1024) : ℤ) : ℝ) / 2 ^ 1024 - y k| ≤ 2⁻¹ ^ 799 := (cut_within (hY k) (by decide)).trans (by norm_num)
  exact Prod.ext (congrArg (Fin.ofNat _) (first_near (h j).1 (near _) (near _)))
    (congrArg (Fin.ofNat _) (second_near (h j).1 (h j).2 (near _) (near _)))

end Glaze.Game.Line.Turn
