import Graupel.Masked.Judge.Proof.Tail
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
/-! # Bounds on the normal tail from two convergents of its continued fraction, and a kit on rational numbers -/
namespace Graupel.Masked.Judge
open Set Filter Topology Real

theorem hasDerivAt_phi (x : ℝ) : HasDerivAt phi (-x * phi x) x := by
  unfold phi
  have h : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv (by simp; ring)
  exact (h.exp.div_const _).congr_deriv (by ring)

theorem phi_top : Tendsto phi atTop (𝓝 0) := by
  unfold phi
  have h : Tendsto (fun t : ℝ => -t ^ 2 / 2) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (α := ℝ) two_ne_zero)).atBot_div_const two_pos
  simpa using (tendsto_exp_atBot.comp h).div_const √(2 * π)

/-- If `x r - r' - 1` has the sign `e`, then so has `phi r - tail`. -/
theorem mills {r r' : ℝ → ℝ} (e : ℝ) (hr : ∀ x, 0 < x → HasDerivAt r (r' x) x) (hs : ∀ x, 0 < x → 0 ≤ e * (x * r x - r' x - 1))
    (hb : ∀ x, 1 ≤ x → 0 ≤ r x ∧ r x ≤ 1) {x : ℝ} (hx : 0 < x) : 0 ≤ e * (phi x * r x - tail x) := by
  have d : ∀ y, 0 < y → HasDerivAt (fun y => e * (phi y * r y - tail y)) (-(phi y * (e * (y * r y - r' y - 1)))) y := fun y hy =>
    ((((hasDerivAt_phi y).mul (hr y hy)).sub (hasDerivAt_tail y)).const_mul e).congr_deriv (by ring)
  have a : AntitoneOn (fun y => e * (phi y * r y - tail y)) (Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0) (fun y hy => (d y hy).continuousAt.continuousWithinAt)
      (fun y hy => (d y (interior_subset hy)).differentiableAt.differentiableWithinAt) fun y hy => by
        have hy : 0 < y := interior_subset hy
        rw [(d y hy).deriv]
        exact neg_nonpos.2 (mul_nonneg (phi_pos y).le (hs y hy))
  have l : Tendsto (fun y => phi y * r y) atTop (𝓝 0) :=
    squeeze_zero' ((eventually_ge_atTop 1).mono fun y hy => mul_nonneg (phi_pos y).le (hb y hy).1)
      ((eventually_ge_atTop 1).mono fun y hy => mul_le_of_le_one_right (phi_pos y).le (hb y hy).2) phi_top
  have l2 := (l.sub tail_top).const_mul e
  rw [sub_zero, mul_zero] at l2
  exact le_of_tendsto l2 ((eventually_ge_atTop x).mono fun y hy => a hx (hx.trans_le hy) hy)

/-- The ninth convergent, in `x` and `y = x²`. -/
def upper {F : Type} [Field F] (x y : F) : F :=
  ((((y + 35) * y + 345) * y + 975) * y + 384) / (x * ((((y + 36) * y + 378) * y + 1260) * y + 945))
/-- The tenth convergent. -/
def lower {F : Type} [Field F] (x y : F) : F :=
  x * ((((y + 44) * y + 588) * y + 2640) * y + 2895) / (((((y + 45) * y + 630) * y + 3150) * y + 4725) * y + 945)

theorem poly_der (a b c d e f g h i j k x : ℝ) :
    HasDerivAt (fun x : ℝ => a * x ^ 10 + b * x ^ 9 + c * x ^ 8 + d * x ^ 7 + e * x ^ 6 + f * x ^ 5 + g * x ^ 4 + h * x ^ 3 + i * x ^ 2 + j * x + k)
      (10 * a * x ^ 9 + 9 * b * x ^ 8 + 8 * c * x ^ 7 + 7 * d * x ^ 6 + 6 * e * x ^ 5 + 5 * f * x ^ 4 + 4 * g * x ^ 3 + 3 * h * x ^ 2
        + 2 * i * x + j) x := by
  have p := fun (n : ℕ) (c : ℝ) => (hasDerivAt_pow n x).const_mul c
  exact (((((((((((p 10 a).add (p 9 b)).add (p 8 c)).add (p 7 d)).add (p 6 e)).add (p 5 f)).add (p 4 g)).add (p 3 h)).add (p 2 i)).add
    ((hasDerivAt_id x).const_mul j)).add_const k).congr_deriv (by simp; ring)

theorem powers {x : ℝ} (hx : 1 ≤ x) (n : ℕ) : x ^ n ≤ x ^ (n + 1) := pow_le_pow_right₀ hx n.le_succ

theorem tail_le_upper {x : ℝ} (hx : 0 < x) : tail x ≤ phi x * upper x (x * x) := by
  have := mills (r := fun x => upper x (x * x)) 1 (fun y hy => by
      have := (poly_der 0 0 1 0 35 0 345 0 975 0 384 y).div (poly_der 0 1 0 36 0 378 0 1260 0 945 0 y) (by positivity)
      refine this.congr_of_eventuallyEq (.of_forall fun z => ?_)
      simp only [upper, Pi.div_apply]; ring)
    (fun y hy => by
      refine le_of_le_of_eq (b := 362880 / (y ^ 9 + 36 * y ^ 7 + 378 * y ^ 5 + 1260 * y ^ 3 + 945 * y) ^ 2) (by positivity) ?_
      simp only [upper]; field_simp; ring)
    (fun y hy => by
      have : 0 < y := by linarith
      refine ⟨by unfold upper; positivity, ?_⟩
      unfold upper
      rw [div_le_one (by positivity)]
      nlinarith [powers hy 8, powers hy 6, powers hy 4, powers hy 2, pow_pos this 7, pow_pos this 5, pow_pos this 3]) hx
  linarith

theorem lower_le_tail {x : ℝ} (hx : 0 < x) : phi x * lower x (x * x) ≤ tail x := by
  have := mills (r := fun x => lower x (x * x)) (-1) (fun y hy => by
      have := (poly_der 0 1 0 44 0 588 0 2640 0 2895 0 y).div (poly_der 1 0 45 0 630 0 3150 0 4725 0 945 y) (by positivity)
      refine this.congr_of_eventuallyEq (.of_forall fun z => ?_)
      simp only [lower, Pi.div_apply]; ring)
    (fun y hy => by
      refine le_of_le_of_eq (b := 3628800 / (y ^ 10 + 45 * y ^ 8 + 630 * y ^ 6 + 3150 * y ^ 4 + 4725 * y ^ 2 + 945) ^ 2) (by positivity) ?_
      simp only [lower]; field_simp; ring)
    (fun y hy => by
      have : 0 < y := by linarith
      refine ⟨by unfold lower; positivity, ?_⟩
      unfold lower
      rw [div_le_one (by positivity)]
      nlinarith [powers hy 9, powers hy 7, powers hy 5, powers hy 3, powers hy 1, pow_pos this 8, pow_pos this 6, pow_pos this 4,
        pow_pos this 2]) hx
  linarith

theorem root_two_pi : (2.506628274 : ℝ) ≤ √(2 * π) ∧ √(2 * π) ≤ 2.506628275 :=
  ⟨le_sqrt_of_sq_le (by linarith [pi_gt_d20]), sqrt_le_iff.2 ⟨by norm_num, by linarith [pi_lt_d20]⟩⟩

/-! ## The kit -/

/-- Rounding down to 64 binary places. -/
def down (a : ℚ) : ℚ := (⌊a * 2 ^ 64⌋ : ℚ) / 2 ^ 64
/-- Rounding up. -/
def up (a : ℚ) : ℚ := down a + 1 / 2 ^ 64

theorem down_le (a : ℚ) : down a ≤ a := by
  rw [down, div_le_iff₀ (by positivity)]; exact Int.floor_le _
theorem down_nonneg {a : ℚ} (h : 0 ≤ a) : 0 ≤ down a := by
  have : 0 ≤ ⌊a * 2 ^ 64⌋ := Int.floor_nonneg.2 (by positivity)
  unfold down; positivity
theorem le_up (a : ℚ) : a ≤ up a := by
  rw [up, down, ← add_div, le_div_iff₀ (by positivity)]; exact (Int.lt_floor_add_one _).le

/-- Squaring `k` times, with a rounding after each step. -/
def squares (r : ℚ → ℚ) : ℕ → ℚ → ℚ
  | 0, a => a
  | k + 1, a => squares r k (r (a * a))

theorem squares_down (k : ℕ) {a : ℚ} {z : ℝ} (h0 : 0 ≤ a) (h : a ≤ exp z) : (squares down k a : ℝ) ≤ exp (2 ^ k * z) := by
  induction k generalizing a z with
  | zero => simpa [squares] using h
  | succ k ih =>
    have a0 : (0 : ℝ) ≤ a := by exact_mod_cast h0
    have : (down (a * a) : ℝ) ≤ exp (2 * z) := by
      refine le_trans (by exact_mod_cast down_le (a * a) : (down (a * a) : ℝ) ≤ a * a) ?_
      rw [two_mul, exp_add]; exact mul_le_mul h h a0 (exp_pos _).le
    rw [squares, pow_succ, mul_assoc]
    exact ih (down_nonneg (mul_self_nonneg a)) this

theorem squares_up (k : ℕ) {a : ℚ} {z : ℝ} (h : exp z ≤ a) : exp (2 ^ k * z) ≤ (squares up k a : ℝ) := by
  induction k generalizing a z with
  | zero => simpa [squares] using h
  | succ k ih =>
    have : exp (2 * z) ≤ (up (a * a) : ℝ) := by
      refine le_trans ?_ (by exact_mod_cast le_up (a * a) : (a : ℝ) * a ≤ up (a * a))
      rw [two_mul, exp_add]; exact mul_le_mul h h (exp_pos _).le ((exp_pos _).le.trans h)
    rw [squares, pow_succ, mul_assoc]
    exact ih this

/-- Twelve terms of the series of the exponential, and a multiple `c` of the next. -/
def series {F : Type} [Field F] (c z : F) : F :=
  1 + z * (1 + z / 2 * (1 + z / 3 * (1 + z / 4 * (1 + z / 5 * (1 + z / 6 * (1 + z / 7 * (1 + z / 8 * (1 + z / 9 * (1 + z / 10 *
    (1 + z / 11 * (1 + z / 12 * c)))))))))))

theorem series_le {z : ℝ} (h : 0 ≤ z) : series 0 z ≤ exp z := by
  refine le_of_eq_of_le ?_ (sum_le_exp_of_nonneg h 12)
  simp only [series, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring

theorem le_series {z : ℝ} (h : 0 ≤ z) (h1 : z ≤ 1) : exp z ≤ series (13 / 12) z := by
  refine le_of_le_of_eq (exp_bound' h h1 (n := 12) (by norm_num)) ?_
  simp only [series, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring

/-- A lower bound on `exp y`. -/
def expLo (y : ℚ) : ℚ := squares down 7 (down (series 0 (down (y / 128))))
/-- An upper bound on `exp y`. -/
def expHi (y : ℚ) : ℚ := squares up 7 (up (series (13 / 12) (up (y / 128))))

theorem expLo_le {y : ℚ} (h : 0 ≤ y) : (expLo y : ℝ) ≤ exp y := by
  have z0 : 0 ≤ down (y / 128) := down_nonneg (by positivity)
  have z1 : (down (y / 128) : ℝ) ≤ y / 128 := by exact_mod_cast down_le (y / 128)
  have s0 : 0 ≤ series 0 (down (y / 128)) := by unfold series; positivity
  have e : (y : ℝ) = 2 ^ 7 * (y / 128) := by ring
  rw [e]
  refine squares_down 7 (down_nonneg s0) (le_trans (by exact_mod_cast down_le _ : _ ≤ ((series 0 (down (y / 128)) : ℚ) : ℝ)) ?_)
  refine le_trans (le_of_eq ?_) ((series_le (by exact_mod_cast z0)).trans (exp_le_exp.2 z1))
  simp only [series]; push_cast; rfl

theorem le_expHi {y : ℚ} (h : 0 ≤ y) (h1 : up (y / 128) ≤ 1) : exp y ≤ (expHi y : ℝ) := by
  have z1 : (y : ℝ) / 128 ≤ up (y / 128) := by exact_mod_cast le_up (y / 128)
  have y0 : (0 : ℝ) ≤ y := by exact_mod_cast h
  have e : (y : ℝ) = 2 ^ 7 * (y / 128) := by ring
  rw [e]
  refine squares_up 7 (le_trans ?_ (by exact_mod_cast le_up _ : ((series (13 / 12) (up (y / 128)) : ℚ) : ℝ) ≤ _))
  refine ((exp_le_exp.2 z1).trans (le_series (le_trans (by positivity) z1) (by exact_mod_cast h1))).trans (le_of_eq ?_)
  simp only [series]; push_cast; rfl

/-- The test that `k` times the tail at `x` is at most `b`. -/
def under (k x b : ℚ) : Bool := 0 < x && 0 ≤ b && k * upper x (x * x) ≤ b * (expLo (x * x / 2) * 2.506628274)
/-- The test that `k` times the tail at `x` exceeds `b`. -/
def above (k x b : ℚ) : Bool := 0 < x && x ≤ 15 && b * (expHi (x * x / 2) * 2.506628275) < k * lower x (x * x)

theorem phi_div (x : ℝ) : phi x = 1 / (exp (x * x / 2) * √(2 * π)) := by
  rw [phi, neg_div, exp_neg, sq]; field_simp

theorem of_under {k x b : ℚ} (h : under k x b = true) (hk : 0 ≤ k) {y : ℝ} (hy : x ≤ y) : k * tail y ≤ b := by
  simp only [under, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, hb⟩, h⟩ := h
  have x0 : (0 : ℝ) < x := by exact_mod_cast h0
  have b0 : (0 : ℝ) ≤ b := by exact_mod_cast hb
  have k0 : (0 : ℝ) ≤ k := by exact_mod_cast hk
  have e := expLo_le (y := x * x / 2) (by positivity)
  have h' : (k : ℝ) * upper (x : ℝ) (x * x) ≤ b * (expLo (x * x / 2) * 2.506628274) := by
    have := (Rat.cast_le (K := ℝ)).2 h
    simp only [upper] at this ⊢; push_cast at this ⊢; exact this
  push_cast at e
  refine (mul_le_mul_of_nonneg_left ((tail_anti hy).trans (tail_le_upper x0)) k0).trans ?_
  rw [phi_div, one_div, mul_left_comm, inv_mul_le_iff₀ (by positivity), mul_comm _ (b : ℝ)]
  exact h'.trans (mul_le_mul_of_nonneg_left (mul_le_mul e root_two_pi.1 (by norm_num) (exp_pos _).le) b0)

theorem of_above {k x b : ℚ} (h : above k x b = true) (hk : 0 ≤ k) (hb : 0 ≤ b) {y : ℝ} (hy : y ≤ x) : b < k * tail y := by
  simp only [above, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h⟩ := h
  have x0 : (0 : ℝ) < x := by exact_mod_cast h0
  have b0 : (0 : ℝ) ≤ b := by exact_mod_cast hb
  have k0 : (0 : ℝ) ≤ k := by exact_mod_cast hk
  have e := le_expHi (y := x * x / 2) (by positivity) (by
    have := down_le (x * x / 2 / 128)
    have : x * x ≤ 15 * 15 := mul_le_mul h1 h1 h0.le (by norm_num)
    rw [up]; norm_num at *; linarith)
  have h' : b * (expHi (x * x / 2) * 2.506628275) < (k : ℝ) * lower (x : ℝ) (x * x) := by
    have := (Rat.cast_lt (K := ℝ)).2 h
    simp only [lower] at this ⊢; push_cast at this ⊢; exact this
  push_cast at e
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left ((lower_le_tail x0).trans (tail_anti hy)) k0)
  rw [phi_div, one_div, mul_left_comm, lt_inv_mul_iff₀ (by positivity), mul_comm _ (b : ℝ)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul e root_two_pi.2 (sqrt_nonneg _) ((exp_pos _).le.trans e)) b0) h'

/-- Steps of Newton's rule for an integer root. -/
def newton (n : ℕ) : ℕ → ℕ → ℕ
  | 0, s => s
  | k + 1, s => newton n k ((s + n / s) / 2)
/-- A value near the root of `y`. Each use tests it. -/
def root (y : ℚ) (d : ℤ) : ℚ := ((newton ⌊y * 2 ^ 80⌋.toNat 40 (2 ^ 64) + d : ℤ) : ℚ) / 2 ^ 40

end Graupel.Masked.Judge
