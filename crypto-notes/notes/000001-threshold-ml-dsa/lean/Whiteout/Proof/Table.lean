import Whiteout.Statement.Steer
/-! # The table of cosines

Up to an eighth of the circle, cosine and sine are bounded by Taylor polynomials at a rational point near the angle, and
the kernel checks the inequalities on integers. The other entries follow by symmetry. -/
noncomputable section
namespace Whiteout

/-- The Taylor polynomials of cosine and sine, of degrees 14 and 15. -/
def Pc (θ : ℝ) : ℝ := ∑ i ∈ Finset.range 8, (-1 : ℝ) ^ i * θ ^ (2 * i) / ((2 * i).factorial : ℝ)
def Ps (θ : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 8, (-1 : ℝ) ^ i * θ ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ)

open Complex in
theorem exp_split (θ : ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range (2 * N), ((θ : ℂ) * I) ^ m / (m.factorial : ℂ) =
      ((∑ i ∈ Finset.range N, (-1 : ℝ) ^ i * θ ^ (2 * i) / ((2 * i).factorial : ℝ) : ℝ) : ℂ) +
      ((∑ i ∈ Finset.range N, (-1 : ℝ) ^ i * θ ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ) : ℝ) : ℂ) * I := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e2 : 2 * (N + 1) = 2 * N + 1 + 1 := by ring
    rw [e2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ (n := N),
      Finset.sum_range_succ (n := N)]
    have h1 : ((θ : ℂ) * I) ^ (2 * N) = (((-1 : ℝ) ^ N * θ ^ (2 * N) : ℝ) : ℂ) := by
      rw [mul_pow, pow_mul I, I_sq]; push_cast; ring
    have h2 : ((θ : ℂ) * I) ^ (2 * N + 1) = (((-1 : ℝ) ^ N * θ ^ (2 * N + 1) : ℝ) : ℂ) * I := by
      rw [pow_succ, h1]; push_cast; ring
    rw [h1, h2]; push_cast; ring

/-- Their remainders on `[0, 1]`. -/
theorem taylor (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    |Real.cos θ - Pc θ| ≤ θ ^ 16 * (17 / (20922789888000 * 16)) ∧
    |Real.sin θ - Ps θ| ≤ θ ^ 16 * (17 / (20922789888000 * 16)) := by
  have hx : ‖(θ : ℂ) * Complex.I‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have hb := Complex.exp_bound hx (n := 16) (by norm_num)
  rw [show (16 : ℕ) = 2 * 8 from rfl, exp_split θ 8, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin] at hb
  have hn : ‖(θ : ℂ) * Complex.I‖ = θ := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  rw [hn] at hb
  have hf : ((Nat.succ 16 : ℕ) : ℝ) * ((Nat.factorial 16 : ℕ) * ((2 * 8 : ℕ) : ℝ))⁻¹ = 17 / (20922789888000 * 16) := by
    norm_num [Nat.factorial]
  rw [hf] at hb
  set z : ℂ := (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I - ((Pc θ : ℂ) + (Ps θ : ℂ) * Complex.I) with hz
  have hre : z.re = Real.cos θ - Pc θ := by simp [hz, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have him : z.im = Real.sin θ - Ps θ := by simp [hz, Complex.sin_ofReal_re]
  refine ⟨?_, ?_⟩
  · rw [← hre]; exact (Complex.abs_re_le_norm z).trans hb
  · rw [← him]; exact (Complex.abs_im_le_norm z).trans hb

/-- The polynomials at a rational point `a/b`, as integers over `14! b^14` and `15! b^15`. -/
def cInt (a b : ℤ) : ℤ :=
  87178291200 * b ^ 14 - 43589145600 * a ^ 2 * b ^ 12 + 3632428800 * a ^ 4 * b ^ 10 - 121080960 * a ^ 6 * b ^ 8
    + 2162160 * a ^ 8 * b ^ 6 - 24024 * a ^ 10 * b ^ 4 + 182 * a ^ 12 * b ^ 2 - a ^ 14
def sInt (a b : ℤ) : ℤ :=
  1307674368000 * a * b ^ 14 - 217945728000 * a ^ 3 * b ^ 12 + 10897286400 * a ^ 5 * b ^ 10
    - 259459200 * a ^ 7 * b ^ 8 + 3603600 * a ^ 9 * b ^ 6 - 32760 * a ^ 11 * b ^ 4 + 210 * a ^ 13 * b ^ 2 - a ^ 15

theorem Pc_rat (a b : ℤ) (hb : b ≠ 0) : Pc ((a : ℝ) / b) = (cInt a b : ℝ) / (87178291200 * (b : ℝ) ^ 14) := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  unfold Pc cInt
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast
  field_simp
  ring

theorem Ps_rat (a b : ℤ) (hb : b ≠ 0) : Ps ((a : ℝ) / b) = (sInt a b : ℝ) / (1307674368000 * (b : ℝ) ^ 15) := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  unfold Ps sInt
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast
  field_simp
  ring

/-- A rational point near `π k/256`. -/
def aK (k : ℕ) : ℤ := 314159265358979323846 * k
def BB : ℤ := 256 * 10 ^ 20

/-- The tests on integers that the kernel runs. -/
def chkC (k : ℕ) : Bool :=
  decide (10000 * |2 ^ 24 * cInt (aK k) BB - quarter.getD k 0 * (87178291200 * BB ^ 14)| ≤ 4999 * (87178291200 * BB ^ 14))
def chkS (k : ℕ) : Bool :=
  decide (10000 * |2 ^ 24 * sInt (aK k) BB - quarter.getD (128 - k) 0 * (1307674368000 * BB ^ 15)| ≤
    4999 * (1307674368000 * BB ^ 15))

theorem cert : ∀ k < 65, chkC k = true ∧ chkS k = true := by decide +kernel

open Real
theorem BB_pos : (0 : ℝ) < (BB : ℝ) := by unfold BB; positivity

theorem theta0 (k : ℕ) (hk : k < 65) :
    0 ≤ (aK k : ℝ) / BB ∧ (aK k : ℝ) / BB ≤ 1 ∧ |π * k / 256 - (aK k : ℝ) / BB| ≤ 1 / 10 ^ 20 := by
  have hk' : (k : ℝ) ≤ 64 := by exact_mod_cast (by omega : k ≤ 64)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e : (aK k : ℝ) / BB = 3.14159265358979323846 * k / 256 := by
    unfold aK BB; push_cast; field_simp; ring
  have p1 := pi_gt_d20
  have p2 := pi_lt_d20
  rw [e]
  refine ⟨by positivity, by nlinarith, ?_⟩
  rw [abs_le]
  constructor <;> nlinarith

theorem chk_real {X D : ℤ} (hD : 0 < D) (h : 10000 * |X| ≤ 4999 * D) : |(X : ℝ) / D| ≤ 4999 / 10000 := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have h' : ((10000 * |X| : ℤ) : ℝ) ≤ ((4999 * D : ℤ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  rw [abs_div, abs_of_pos hD', div_le_iff₀ hD']
  linarith

theorem taylor_num (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : θ ^ 16 * (17 / (20922789888000 * 16)) ≤ 17 / (20922789888000 * 16) := by
  have : θ ^ 16 ≤ 1 := pow_le_one₀ h0 h1
  have hp : (0 : ℝ) ≤ 17 / (20922789888000 * 16) := by positivity
  nlinarith

theorem base_cos (k : ℕ) (hk : k < 65) : |2 ^ 24 * Real.cos (π * k / 256) - quarter.getD k 0| < 1 / 2 := by
  obtain ⟨h0, h1, hπ⟩ := theta0 k hk
  set θ := (aK k : ℝ) / BB with hθ
  have hc := (cert k hk).1
  simp only [chkC, decide_eq_true_eq] at hc
  have hD : (0 : ℤ) < 87178291200 * BB ^ 14 := by unfold BB; positivity
  have hr := chk_real hD hc
  have e : ((2 ^ 24 * cInt (aK k) BB - quarter.getD k 0 * (87178291200 * BB ^ 14) : ℤ) : ℝ) / ((87178291200 * BB ^ 14 : ℤ) : ℝ)
      = 2 ^ 24 * Pc θ - quarter.getD k 0 := by
    rw [hθ, Pc_rat _ _ (by unfold BB; positivity)]
    have : (0 : ℝ) < 87178291200 * (BB : ℝ) ^ 14 := by have := BB_pos; positivity
    have hB : (BB : ℝ) ≠ 0 := BB_pos.ne'
    push_cast
    field_simp
    ring
  rw [e] at hr
  have ht := (taylor θ h0 h1).1
  have hn := taylor_num θ h0 h1
  have hl := abs_cos_sub_cos_le (π * k / 256) θ
  have : |2 ^ 24 * Real.cos (π * k / 256) - quarter.getD k 0| ≤ 2 ^ 24 * |Real.cos (π * k / 256) - Real.cos θ|
      + 2 ^ 24 * |Real.cos θ - Pc θ| + |2 ^ 24 * Pc θ - quarter.getD k 0| := by
    have := abs_add_three (2 ^ 24 * (Real.cos (π * k / 256) - Real.cos θ)) (2 ^ 24 * (Real.cos θ - Pc θ))
      (2 ^ 24 * Pc θ - quarter.getD k 0)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 24)] at this
    have e2 : 2 ^ 24 * (Real.cos (π * k / 256) - Real.cos θ) + 2 ^ 24 * (Real.cos θ - Pc θ) + (2 ^ 24 * Pc θ - quarter.getD k 0)
        = 2 ^ 24 * Real.cos (π * k / 256) - quarter.getD k 0 := by ring
    rw [e2] at this
    exact this
  nlinarith [abs_nonneg (Real.cos (π * k / 256) - Real.cos θ)]

theorem base_sin (k : ℕ) (hk : k < 65) : |2 ^ 24 * Real.sin (π * k / 256) - quarter.getD (128 - k) 0| < 1 / 2 := by
  obtain ⟨h0, h1, hπ⟩ := theta0 k hk
  set θ := (aK k : ℝ) / BB with hθ
  have hc := (cert k hk).2
  simp only [chkS, decide_eq_true_eq] at hc
  have hD : (0 : ℤ) < 1307674368000 * BB ^ 15 := by unfold BB; positivity
  have hr := chk_real hD hc
  have e : ((2 ^ 24 * sInt (aK k) BB - quarter.getD (128 - k) 0 * (1307674368000 * BB ^ 15) : ℤ) : ℝ) /
      ((1307674368000 * BB ^ 15 : ℤ) : ℝ) = 2 ^ 24 * Ps θ - quarter.getD (128 - k) 0 := by
    rw [hθ, Ps_rat _ _ (by unfold BB; positivity)]
    have : (0 : ℝ) < 1307674368000 * (BB : ℝ) ^ 15 := by have := BB_pos; positivity
    have hB : (BB : ℝ) ≠ 0 := BB_pos.ne'
    push_cast
    field_simp
    ring
  rw [e] at hr
  have ht := (taylor θ h0 h1).2
  have hn := taylor_num θ h0 h1
  have hl := abs_sin_sub_sin_le (π * k / 256) θ
  have : |2 ^ 24 * Real.sin (π * k / 256) - quarter.getD (128 - k) 0| ≤ 2 ^ 24 * |Real.sin (π * k / 256) - Real.sin θ|
      + 2 ^ 24 * |Real.sin θ - Ps θ| + |2 ^ 24 * Ps θ - quarter.getD (128 - k) 0| := by
    have := abs_add_three (2 ^ 24 * (Real.sin (π * k / 256) - Real.sin θ)) (2 ^ 24 * (Real.sin θ - Ps θ))
      (2 ^ 24 * Ps θ - quarter.getD (128 - k) 0)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 24)] at this
    have e2 : 2 ^ 24 * (Real.sin (π * k / 256) - Real.sin θ) + 2 ^ 24 * (Real.sin θ - Ps θ) + (2 ^ 24 * Ps θ - quarter.getD (128 - k) 0)
        = 2 ^ 24 * Real.sin (π * k / 256) - quarter.getD (128 - k) 0 := by ring
    rw [e2] at this
    exact this
  nlinarith [abs_nonneg (Real.sin (π * k / 256) - Real.sin θ)]

theorem base (k : ℕ) (hk : k ≤ 128) : |2 ^ 24 * Real.cos (π * k / 256) - quarter.getD k 0| < 1 / 2 := by
  by_cases h : k < 65
  · exact base_cos k h
  · have h' := base_sin (128 - k) (by omega)
    rw [show 128 - (128 - k) = k by omega] at h'
    have e : Real.cos (π * k / 256) = Real.sin (π * ((128 - k : ℕ) : ℝ) / 256) := by
      rw [Nat.cast_sub (by omega), ← Real.cos_pi_div_two_sub]
      congr 1; push_cast; ring
    rw [e]; exact h'

theorem round_of {x : ℝ} {z : ℤ} (h : |x - z| < 1 / 2) : round x = z := by
  rw [round_eq, Int.floor_eq_iff]
  rw [abs_lt] at h
  constructor <;> linarith
theorem round_neg_of {x y : ℝ} {z : ℤ} (e : x = -y) (h : |2 ^ 24 * y - z| < 1 / 2) : round (2 ^ 24 * x) = -z :=
  round_of (by rw [e, ← abs_neg]; convert h using 2; push_cast; ring)

theorem cosines : Cosines := fun m hm => by
  unfold cosine
  split_ifs with h1 h2 h3
  · exact round_of (base m h1)
  · refine round_neg_of ?_ (base (256 - m) (by omega))
    rw [Nat.cast_sub h2, show π * ((256 : ℕ) - (m : ℝ)) / 256 = π - π * m / 256 by push_cast; ring, Real.cos_pi_sub, neg_neg]
  · refine round_neg_of ?_ (base (m - 256) (by omega))
    rw [Nat.cast_sub (by omega), show π * ((m : ℝ) - (256 : ℕ)) / 256 = π * m / 256 - π by push_cast; ring,
      Real.cos_sub_pi, neg_neg]
  · refine round_of ?_
    have := base (512 - m) (by omega)
    rwa [Nat.cast_sub hm.le, show π * ((512 : ℕ) - (m : ℝ)) / 256 = -(π * m / 256) + 2 * π by push_cast; ring,
      Real.cos_add_two_pi, Real.cos_neg] at this
end Whiteout
