import Nunatak.Band.Proof.Mean.RunsTaylor
import Nunatak.Band.Proof.Env
import Common.Regularity.Proof.WindowsDirichlet
/-! # Rational bounds for the modulus of a window on an interval of sizes

For a frequency of size n, the mean character of W consecutive values has modulus |sin(π W n/q)| / (W sin(π n/q)). On an
interval of sizes [a, b] it is bounded by rational numbers that a kernel check can evaluate:
* on the main lobe (W b ≤ q), since sin u / u falls on [0, π] and t / sin t ≤ 1 / (1 - t^2/6);
* on one half period of sin(π W n/q), by the value of |sin| at the end of the interval nearer the peak, over W times a lower
  bound for sin(π a/q), so that the bound follows the side lobes;
* anywhere, by 1 / (W sin(π a/q)) and by 1.
The sines and cosines are replaced by their Taylor polynomials of degree 7 to 9, and π by its value to 20 decimals. -/
noncomputable section
namespace Nunatak.Band.Mean
open Classical Finset Real Common Common.Regularity Common.Regularity.Windows Common.Regularity.Num

/-- π to 20 decimals, from below and from above. -/
def piLo : ℚ := 314159265358979323846 / 10 ^ 20
def piHi : ℚ := 314159265358979323847 / 10 ^ 20

theorem piLo_lt : (piLo : ℝ) < π := by
  have := pi_gt_d20
  unfold piLo; push_cast; norm_num at this ⊢; linarith

theorem pi_lt_piHi : π < piHi := by
  have := pi_lt_d20
  unfold piHi; push_cast; norm_num at this ⊢; linarith

/-- The Taylor polynomials: sin7 is below sin, cos8 is above cos, and sinc9 u is above sin u / u, for u at least 0. -/
def sin7 (x : ℚ) : ℚ := x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040
def cos8 (x : ℚ) : ℚ := 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320
def sinc9 (u : ℚ) : ℚ := 1 - u ^ 2 / 6 + u ^ 4 / 120 - u ^ 6 / 5040 + u ^ 8 / 362880

/-- An upper bound for sin(π d) when 0 ≤ d ≤ 1/2. -/
def sinHalf (d : ℚ) : ℚ := min (piHi * d) (cos8 (piLo * (1 / 2 - d)))

/-- A lower bound for sin(π n'/q) at every size n' from n to q/2. -/
def sinAt (n : ℕ) : ℚ := sin7 (piLo * n / 8380417)

/-- The bound on the main lobe. -/
def lobeB (W a b : ℕ) : ℚ :=
  if W * b ≤ 8380417 ∧ (piHi * b / 8380417) ^ 2 < 6 then
    sinc9 (W * piLo * a / 8380417) / (1 - (piHi * b / 8380417) ^ 2 / 6)
  else 1

/-- The index of the half period of sin(π W n/q) that holds the size a. -/
def half (W a : ℕ) : ℕ := 2 * W * a / 8380417

/-- The distance of the interval's end nearer the peak to the nearest whole number, when [W a/q, W b/q] lies in one half
period: W b/q - k/2 on a rising half, (k + 1)/2 - W a/q on a falling half. -/
def gapD (W a b : ℕ) : ℚ :=
  if half W a % 2 = 0 then ((W * b - half W a / 2 * 8380417 : ℕ) : ℚ) / 8380417
  else (((half W a + 1) / 2 * 8380417 - W * a : ℕ) : ℚ) / 8380417

/-- The bound on the side lobes, and beyond. -/
def sideB (W a b : ℕ) : ℚ :=
  if 0 < sinAt a then
    (if 2 * W * b < (half W a + 1) * 8380417 then sinHalf (gapD W a b) else 1) / (W * sinAt a)
  else 1

/-- The bound on the modulus of a window of W values at sizes from a to b. -/
def dirB (W a b : ℕ) : ℚ := if a = 0 then 1 else min 1 (min (lobeB W a b) (sideB W a b))

/-- The bound on the mean character of W points in two intervals, at sizes from a on. -/
def twoWinB (W a : ℕ) : ℚ := if 0 < sinAt a then min 1 (2 / (W * sinAt a)) else 1

/-! ## The real bounds -/

theorem sin7_le (x : ℚ) (x0 : 0 ≤ x) : (sin7 x : ℝ) ≤ sin x := by
  have := seven_le_sin (x := (x : ℝ)) (by exact_mod_cast x0)
  unfold sin7; push_cast; linarith

theorem cos_le_cos8 (x : ℚ) (x0 : 0 ≤ x) : cos x ≤ (cos8 x : ℝ) := by
  have := cos_le_eight (x := (x : ℝ)) (by exact_mod_cast x0)
  unfold cos8; push_cast; linarith

theorem sin_div_le_sinc9 (u : ℚ) (u0 : 0 < u) : sin u / u ≤ (sinc9 u : ℝ) := by
  have u0' : (0 : ℝ) < u := by exact_mod_cast u0
  have := sin_le_nine (x := (u : ℝ)) u0'.le
  rw [div_le_iff₀ u0']
  unfold sinc9; push_cast
  nlinarith

theorem sin_pi_le_sinHalf {d : ℚ} (d0 : 0 ≤ d) (d1 : d ≤ 1 / 2) : sin (π * d) ≤ (sinHalf d : ℝ) := by
  have d0' : (0 : ℝ) ≤ d := by exact_mod_cast d0
  have d1' : (d : ℝ) ≤ 1 / 2 := by
    have : (d : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast d1
    simpa using this
  have lo := piLo_lt
  have hi := pi_lt_piHi
  have p0 : (0 : ℝ) < piLo := by unfold piLo; norm_num
  unfold sinHalf
  push_cast
  refine le_min ((sin_le (by positivity)).trans (by nlinarith)) ?_
  have e : sin (π * d) = cos (π * (1 / 2 - d)) := by
    rw [← cos_pi_div_two_sub]; ring_nf
  rw [e]
  have g : (0 : ℚ) ≤ piLo * (1 / 2 - d) := mul_nonneg (by unfold piLo; norm_num) (by linarith)
  refine le_trans ?_ (by exact_mod_cast cos_le_cos8 _ g)
  push_cast
  refine cos_le_cos_of_nonneg_of_le_pi (by nlinarith) (by nlinarith [pi_pos]) (by nlinarith)

theorem ang_eq (n : ℕ) : ang n = π * n / 8380417 := rfl

/-- The sine of the angle of any size from a on is at least sinAt a. -/
theorem sinAt_le {a n : ℕ} (ha : a ≤ n) (hn : n ≤ 4190208) : (sinAt a : ℝ) ≤ sin (ang n) := by
  have lo := piLo_lt
  have p0 : (0 : ℝ) < piLo := by unfold piLo; norm_num
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have an : (a : ℝ) ≤ n := by exact_mod_cast ha
  have g : (0 : ℚ) ≤ piLo * a / 8380417 := by unfold piLo; positivity
  refine le_trans (by unfold sinAt; exact_mod_cast sin7_le _ g) ?_
  push_cast
  refine sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [pi_pos]) (ang_le hn) ?_
  rw [ang_eq]
  gcongr

/-- The modulus is at most one over W times any positive lower bound for the sine of the angle. -/
theorem dir_le_of_sin {W : ℕ} (W0 : 0 < W) (hW : W ≤ q) {x : Fq} (hx : x ≠ 0) {s h : ℝ} (s0 : 0 < s)
    (hs : s ≤ sin (ang x.valMinAbs.natAbs)) (hh : |sin (ang x.valMinAbs.natAbs * W)| ≤ h) : dir W x ≤ h / (W * s) := by
  have w : (0 : ℝ) < W := by exact_mod_cast W0
  rw [dir_eq hW hx]
  exact div_le_div₀ ((abs_nonneg _).trans hh) hh (by positivity) (mul_le_mul_of_nonneg_left hs w.le)

/-! ## The bounds on an interval of sizes -/

theorem ne_zero_of_size {x : Fq} {a : ℕ} (a0 : 0 < a) (ha : a ≤ x.valMinAbs.natAbs) : x ≠ 0 := by
  rintro rfl; simp at ha; omega

/-- The main lobe: sin u / u falls, and t / sin t ≤ 1 / (1 - t^2/6). -/
theorem dir_le_lobeB {W : ℕ} (W0 : 0 < W) (hW : W ≤ q) {x : Fq} {a b : ℕ} (a0 : 0 < a) (ha : a ≤ x.valMinAbs.natAbs)
    (hb : x.valMinAbs.natAbs ≤ b) : dir W x ≤ lobeB W a b := by
  have one : dir W x ≤ 1 := ((shape_dir W0 hW).2 x).2
  unfold lobeB
  split_ifs with hc
  · obtain ⟨c1, c2⟩ := hc
    have hx := ne_zero_of_size a0 ha
    set n := x.valMinAbs.natAbs with hn
    have lo := piLo_lt
    have hi := pi_lt_piHi
    have w : (0 : ℝ) < W := by exact_mod_cast W0
    have a0' : (0 : ℝ) < a := by exact_mod_cast a0
    have an : (a : ℝ) ≤ n := by exact_mod_cast ha
    have nb : (n : ℝ) ≤ b := by exact_mod_cast hb
    have wb : (W : ℝ) * b ≤ 8380417 := by exact_mod_cast c1
    have p0 : (0 : ℝ) < piLo := by unfold piLo; norm_num
    rw [dir_eq hW hx]
    set t := ang n with ht
    have t0 : 0 < t := by
      rw [ht, ang_eq]
      exact div_pos (mul_pos pi_pos (by exact_mod_cast (show 0 < n by omega))) (by norm_num)
    have st : 0 < sin t := sin_ang_pos hx
    have uπ : t * W ≤ π := by
      rw [ht, ang_eq, div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
      nlinarith [pi_pos, mul_le_mul_of_nonneg_left nb w.le]
    have su : 0 ≤ sin (t * W) := sin_nonneg_of_nonneg_of_le_pi (by positivity) uπ
    rw [abs_of_nonneg su]
    set U : ℚ := W * piLo * a / 8380417 with hU
    set V : ℚ := piHi * b / 8380417 with hV
    have U0 : (0 : ℚ) < U := by rw [hU]; unfold piLo; positivity
    have U' : (U : ℝ) = W * piLo * a / 8380417 := by rw [hU]; push_cast; ring
    have V' : (V : ℝ) = piHi * b / 8380417 := by rw [hV]; push_cast; ring
    have Ut : (U : ℝ) ≤ t * W := by
      rw [U', ht, ang_eq]
      have : (piLo : ℝ) * a ≤ π * n := mul_le_mul lo.le an a0'.le pi_pos.le
      rw [div_mul_eq_mul_div]
      gcongr ?_ / _
      nlinarith
    have tV : t ≤ V := by
      rw [V', ht, ang_eq]
      gcongr ?_ / _
      exact mul_le_mul hi.le nb (Nat.cast_nonneg _) (p0.trans (lo.trans hi)).le
    have V6 : (V : ℝ) ^ 2 < 6 := by exact_mod_cast c2
    have k1 : sin (t * W) / (t * W) ≤ sin U / U := sin_div_anti (by exact_mod_cast U0) Ut uπ
    have k2 := sin_div_le_sinc9 U U0
    have k3 : t / sin t ≤ 1 / (1 - (V : ℝ) ^ 2 / 6) := by
      have g := sin_ge_sub_cube t0.le
      have tt : t ^ 2 ≤ (V : ℝ) ^ 2 := by gcongr
      have pos : 0 < 1 - (V : ℝ) ^ 2 / 6 := by linarith
      rw [div_le_div_iff₀ st pos]
      nlinarith [mul_le_mul_of_nonneg_left tt t0.le]
    have e : sin (t * W) / (W * sin t) = sin (t * W) / (t * W) * (t / sin t) := by
      field_simp
    rw [e]
    have e2 : ((sinc9 U / (1 - V ^ 2 / 6) : ℚ) : ℝ) = (sinc9 U : ℝ) * (1 / (1 - (V : ℝ) ^ 2 / 6)) := by
      push_cast; ring
    rw [e2]
    exact mul_le_mul (k1.trans k2) k3 (div_nonneg t0.le st.le)
      ((div_nonneg su (by positivity)).trans (k1.trans k2))
  · exact_mod_cast one

theorem abs_sin_eq_sub {z : ℝ} (m : ℕ) (h0 : 0 ≤ z - m * π) (h1 : z - m * π ≤ π) : |sin z| = sin (z - m * π) := by
  have nn : 0 ≤ sin (z - m * π) := sin_nonneg_of_nonneg_of_le_pi h0 h1
  rw [← abs_of_nonneg nn, sin_sub_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

theorem abs_sin_eq_rsub {z : ℝ} (k : ℕ) (h0 : 0 ≤ k * π - z) (h1 : k * π - z ≤ π) : |sin z| = sin (k * π - z) := by
  have nn : 0 ≤ sin (k * π - z) := sin_nonneg_of_nonneg_of_le_pi h0 h1
  rw [← abs_of_nonneg nn, show k * π - z = -z + k * π by ring, sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, sin_neg, abs_neg]

/-- On one half period of sin(π W n/q), |sin| is largest at the end of the interval nearer the peak. -/
theorem abs_sin_le_gap {W a b n : ℕ} (ha : a ≤ n) (hb : n ≤ b) (hs : 2 * W * b < (half W a + 1) * 8380417) :
    |sin (ang n * W)| ≤ sinHalf (gapD W a b) := by
  have hk : half W a * 8380417 ≤ 2 * W * a := Nat.div_mul_le_self _ _
  have wn : W * a ≤ W * n := Nat.mul_le_mul_left W ha
  have wb : W * n ≤ W * b := Nat.mul_le_mul_left W hb
  have e : ang n * W = π * (((W * n : ℕ) : ℝ) / 8380417) := by rw [ang_eq]; push_cast; ring
  rw [e]
  have ya : ((W * a : ℕ) : ℝ) / 8380417 ≤ ((W * n : ℕ) : ℝ) / 8380417 := by
    gcongr ?_ / _; exact_mod_cast wn
  have yb : ((W * n : ℕ) : ℝ) / 8380417 ≤ ((W * b : ℕ) : ℝ) / 8380417 := by
    gcongr ?_ / _; exact_mod_cast wb
  have e2a : 2 * W * a = 2 * (W * a) := by ring
  have e2b : 2 * W * b = 2 * (W * b) := by ring
  rw [e2a] at hk
  rw [e2b] at hs
  generalize ((W * n : ℕ) : ℝ) / 8380417 = y at ya yb ⊢
  have pp := pi_pos
  obtain ⟨m, hm⟩ := Nat.even_or_odd' (half W a)
  rcases hm with hm | hm
  · have c : m * 8380417 ≤ W * b := by
      have h1 : 2 * (m * 8380417) ≤ 2 * (W * a) := by rw [← mul_assoc, ← hm]; exact hk
      exact (Nat.le_of_mul_le_mul_left h1 (by norm_num)).trans (wn.trans wb)
    have g : gapD W a b = ((W * b - m * 8380417 : ℕ) : ℚ) / 8380417 := by
      unfold gapD; rw [if_pos (by omega), show half W a / 2 = m by omega]
    rw [g]
    set d : ℚ := ((W * b - m * 8380417 : ℕ) : ℚ) / 8380417 with hd
    have d' : (d : ℝ) = ((W * b : ℕ) : ℝ) / 8380417 - m := by
      rw [hd]; push_cast [Nat.cast_sub c]; ring
    have y0 : (m : ℝ) ≤ ((W * a : ℕ) : ℝ) / 8380417 := by
      rw [le_div_iff₀ (by norm_num)]
      have : ((2 * m * 8380417 : ℕ) : ℝ) ≤ ((2 * (W * a) : ℕ) : ℝ) := by exact_mod_cast (show 2 * m * 8380417 ≤ 2 * (W * a) by rw [← hm]; exact hk)
      push_cast at this ⊢; linarith
    have y2 : ((W * b : ℕ) : ℝ) / 8380417 < m + 1 / 2 := by
      rw [div_lt_iff₀ (by norm_num)]
      have : ((2 * (W * b) : ℕ) : ℝ) < ((2 * m + 1) * 8380417 : ℕ) := by
        exact_mod_cast (show 2 * (W * b) < (2 * m + 1) * 8380417 by rw [← hm]; exact hs)
      push_cast at this ⊢; linarith
    have d0 : (0 : ℝ) ≤ d := by rw [d']; linarith
    have d1 : (d : ℝ) ≤ 1 / 2 := by rw [d']; linarith
    rw [abs_sin_eq_sub m (by nlinarith) (by nlinarith)]
    have d1q : d ≤ 1 / 2 := by
      have : (d : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by push_cast; exact d1
      exact_mod_cast this
    refine le_trans ?_ (sin_pi_le_sinHalf (by exact_mod_cast d0) d1q)
    exact sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by nlinarith) (by rw [d']; nlinarith)
  · have c : W * a ≤ (m + 1) * 8380417 := by omega
    have g : gapD W a b = (((m + 1) * 8380417 - W * a : ℕ) : ℚ) / 8380417 := by
      unfold gapD; rw [if_neg (by omega), show (half W a + 1) / 2 = m + 1 by omega]
    rw [g]
    set d : ℚ := (((m + 1) * 8380417 - W * a : ℕ) : ℚ) / 8380417 with hd
    have d' : (d : ℝ) = m + 1 - ((W * a : ℕ) : ℝ) / 8380417 := by
      rw [hd]; push_cast [Nat.cast_sub c]; ring
    have y1 : ((W * b : ℕ) : ℝ) / 8380417 < m + 1 := by
      rw [div_lt_iff₀ (by norm_num)]
      have : ((2 * (W * b) : ℕ) : ℝ) < ((2 * m + 2) * 8380417 : ℕ) := by
        exact_mod_cast (show 2 * (W * b) < (2 * m + 2) * 8380417 by rw [show 2 * m + 2 = half W a + 1 by omega]; exact hs)
      push_cast at this ⊢; linarith
    have y2 : (m : ℝ) + 1 / 2 ≤ ((W * a : ℕ) : ℝ) / 8380417 := by
      rw [le_div_iff₀ (by norm_num)]
      have : (((2 * m + 1) * 8380417 : ℕ) : ℝ) ≤ ((2 * (W * a) : ℕ) : ℝ) := by
        exact_mod_cast (show (2 * m + 1) * 8380417 ≤ 2 * (W * a) by rw [← hm]; exact hk)
      push_cast at this ⊢; linarith
    have d0 : (0 : ℝ) ≤ d := by rw [d']; linarith
    have d1 : (d : ℝ) ≤ 1 / 2 := by rw [d']; linarith
    rw [abs_sin_eq_rsub (m + 1) (by push_cast; nlinarith) (by push_cast; nlinarith)]
    have d1q : d ≤ 1 / 2 := by
      have : (d : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by push_cast; exact d1
      exact_mod_cast this
    refine le_trans ?_ (sin_pi_le_sinHalf (by exact_mod_cast d0) d1q)
    push_cast at ya yb y1 y2 d' ⊢
    exact sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by nlinarith) (by rw [d']; nlinarith)

/-- The side lobes, and beyond. -/
theorem dir_le_sideB {W : ℕ} (W0 : 0 < W) (hW : W ≤ q) {x : Fq} {a b : ℕ} (a0 : 0 < a) (ha : a ≤ x.valMinAbs.natAbs)
    (hb : x.valMinAbs.natAbs ≤ b) : dir W x ≤ sideB W a b := by
  have one : dir W x ≤ 1 := ((shape_dir W0 hW).2 x).2
  have hx := ne_zero_of_size a0 ha
  unfold sideB
  split_ifs with hs hc
  · push_cast
    exact dir_le_of_sin W0 hW hx (by exact_mod_cast hs) (sinAt_le ha (size_le x)) (abs_sin_le_gap ha hb hc)
  · push_cast
    exact dir_le_of_sin W0 hW hx (by exact_mod_cast hs) (sinAt_le ha (size_le x)) (abs_sin_le_one _)
  · exact_mod_cast one

/-- The bound on an interval of sizes [a, b] with a > 0. -/
theorem dir_le_dirB {W : ℕ} (W0 : 0 < W) (hW : W ≤ q) {x : Fq} {a b : ℕ} (a0 : 0 < a) (ha : a ≤ x.valMinAbs.natAbs)
    (hb : x.valMinAbs.natAbs ≤ b) : dir W x ≤ dirB W a b := by
  unfold dirB
  rw [if_neg a0.ne']
  push_cast
  exact le_min ((shape_dir W0 hW).2 x).2 (le_min (dir_le_lobeB W0 hW a0 ha hb) (dir_le_sideB W0 hW a0 ha hb))

/-- The bound on the mean character of W points in two intervals, at sizes from a on. -/
theorem twoWin_le {W : ℕ} (W0 : 0 < W) {x : Fq} {a : ℕ} (a0 : 0 < a) (ha : a ≤ x.valMinAbs.natAbs) :
    Env.twoWin W x ≤ twoWinB W a := by
  have hx := ne_zero_of_size a0 ha
  have w : (0 : ℝ) < W := by exact_mod_cast W0
  unfold Env.twoWin twoWinB
  rw [if_neg hx]
  split_ifs with hs
  · push_cast
    refine min_le_min le_rfl (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
    exact mul_le_mul_of_nonneg_left (sinAt_le ha (size_le x)) w.le
  · push_cast; exact min_le_left _ _

end Nunatak.Band.Mean
