import MoulinTables.Witness.Side
import MoulinTables.Witness.Shifts
import MoulinCores.Witness.Smoothing

/-! # Control: too little noise leaves the grid of the narrow part in view -/
noncomputable section
namespace MoulinTables.Witness
open Common Common.Gauss Finset Real Moment
open MoulinCores (bits)
open MoulinCores.Witness (mean_wave mean_affine le_damping one_add_sum_le tsum_mean mean_ne_zero)
open scoped ENNReal

theorem holder_order {β : Type} (T I g : β → ℝ≥0∞) (h0 : ∀ b, I b ≠ 0) (h1 : ∀ b, I b ≠ ⊤) :
    (∑' b, T b * g b) ^ 256 ≤ (∑' b, T b ^ (256 : ℝ) / I b ^ (255 : ℝ)) * (∑' b, I b * g b ^ (256 / 255 : ℝ)) ^ 255 := by
  have h := holder (fun b => T b ^ (256 : ℝ) / I b ^ (255 : ℝ)) (fun b => I b * g b ^ (256 / 255 : ℝ)) (θ := 1 / 256) (by norm_num) (by norm_num)
  refine (pow_le_pow_left' (le_trans (le_of_eq (tsum_congr fun b => ?_)) h) 256).trans_eq ?_
  · rw [ENNReal.div_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, show (256 * (1 / 256) : ℝ) = 1 by norm_num, show (255 * (1 / 256) : ℝ) = 1 - 1 / 256 by norm_num,
      show (256 / 255 * (1 - 1 / 256) : ℝ) = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one, ← mul_assoc,
      ENNReal.div_mul_cancel (ENNReal.rpow_pos (pos_iff_ne_zero.2 (h0 b)) (h1 b)).ne' (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (h1 b))]
  · rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]; norm_num

variable (μ : PMF ℤ) {v V Δ : ℝ}
/-- The moment of order 256 at one place. -/
def momentAt (v V Δ : ℝ) (n : ℤ) (o : ℝ) : ℝ≥0∞ := ∑' z, tiltedAt μ v V Δ n o z ^ (256 : ℝ) / plainAt μ V Δ o z ^ (255 : ℝ)
/-- A test function bounds the moment from below. -/
theorem place_test (hV : 0 < V) (n : ℤ) (o : ℝ) (g : ℤ → ℝ≥0∞) {a b : ℝ≥0∞} (lo : ∀ x : ℤ, a ≤ mean (gauss √V (Δ * x + o)) fun z => g (z + n))
    (hi : ∀ x : ℤ, mean (gauss √V (Δ * x + o)) (fun z => g z ^ (256 / 255 : ℝ)) ≤ b) :
    (.ofReal (totalAt μ v Δ n) * a) ^ 256 ≤ momentAt μ v V Δ n o * b ^ 255 := by
  refine (pow_le_pow_left' ?_ 256).trans ((holder_order (tiltedAt μ v V Δ n o) (plainAt μ V Δ o) g (fun z => mean_ne_zero μ _ _
    μ.support_nonempty.choose_spec fun x => gauss_pos (sqrt_pos.2 hV).ne' _ _) fun z => plainAt_ne_top _ _ _ _ _).trans
    (mul_le_mul_right (pow_le_pow_left' ?_ 255) _))
  · refine (mul_le_mul_left ENNReal.ofReal_toReal_le _).trans ?_
    rw [← mean_mul_const, funext (tiltedAt.eq_1 μ v V Δ n o), tsum_mean]
    refine mean_mono _ fun x _ => ?_
    simp only [mul_assoc, ENNReal.tsum_mul_left]
    refine mul_le_mul_right ((lo x).trans_eq ?_) _
    rw [mean, ← (Equiv.subRight n).tsum_eq]; simp only [Equiv.subRight_apply, sub_add_cancel]
  · rw [funext (plainAt.eq_1 μ V Δ o), tsum_mean]
    exact mean_le μ fun x _ => hi x
theorem place_plain (hV : 0 < V) (n : ℤ) (o : ℝ) : .ofReal (totalAt μ v Δ n) ^ 256 ≤ momentAt μ v V Δ n o := by
  simpa using place_test μ (v := v) (Δ := Δ) hV n o (fun _ => 1) (a := 1) (b := 1) (by simp) (by simp)

/-- The mean of the wave at a shifted place. -/
def wave (Δ : ℝ) (n : ℤ) : ℝ := exp (-(2 * π ^ 2 * 1.3)) * sin (2 * π * (n / Δ))
theorem wave_le (Δ : ℝ) (n : ℤ) : |wave Δ n| ≤ 1 / 2 ^ 30 := by
  rw [wave, abs_mul, abs_of_pos (exp_pos _)]
  refine (mul_le_of_le_one_right (exp_pos _).le (abs_sin_le_one _)).trans ?_
  refine (MoulinCores.exp_le_bits (x := (30 : ℕ)) (by norm_num) (by push_cast; nlinarith [pi_gt_three])).trans_eq (MoulinCores.bits_natCast 30)
theorem place_wave (hΔ : 5498 ≤ Δ) (u : ℝ) (x n : ℤ) :
    |∑' z : ℤ, (gauss √(1.3 * Δ ^ 2) (Δ * x + u) z).toReal * sin (2 * π * ((z + n - u) / Δ)) - wave Δ n| ≤ 1 / 2 ^ 250 := by
  have h := mean_wave (s := √(1.3 * Δ ^ 2)) (τ := 1 / Δ) (le_sqrt_of_sq_le (by nlinarith)) (by positivity)
    (one_div_le_one_div_of_le (by norm_num) (by linarith)) (Δ * x + u) (2 * π * (n / Δ))
  rw [sq_sqrt (by positivity), show 2 * π ^ 2 * (1.3 * Δ ^ 2) * (1 / Δ) ^ 2 = 2 * π ^ 2 * 1.3 by field_simp] at h
  rw [wave]
  convert h using 5 with z
  rw [← sin_sub_int_mul_two_pi _ x]
  exact congrArg (fun y => _ * sin y) (by field_simp; ring)
theorem gain_numbers {w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1 / 2 ^ 60) :
    (1 + 16000 * w - 1 / 2 ^ 240) * (1 + 16384 * w / 255 + 1 / 2 ^ 250) ^ 255 ≤ (1 + 128 * w - 1 / 2 ^ 250) ^ 256 := by
  have a : (1 + 16384 * w / 255 + 1 / 2 ^ 250) ^ 255 ≤ 1 + 16385 * w + 256 / 2 ^ 250 := by
    refine (pow_le_pow_left₀ (by positivity) ((add_assoc ..).trans_le ((add_comm ..).trans_le (add_one_le_exp _))) _).trans ?_
    rw [← exp_nat_mul]
    have := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := (255 : ℕ) * (16384 * w / 255 + 1 / 2 ^ 250)) (by
      rw [abs_le]; push_cast; constructor <;> linarith))).2
    push_cast at this ⊢; nlinarith
  have b := one_add_mul_le_pow (a := 128 * w - 1 / 2 ^ 250) (by clear a; linarith) 256
  rw [← add_sub_assoc] at b
  refine (mul_le_mul_of_nonneg_left a (by clear a b; linarith)).trans (le_trans ?_ b)
  clear a b
  push_cast; nlinarith
theorem place_gain (hΔ : 5498 ≤ Δ) (n : ℤ) (o : ℝ) :
    .ofReal (totalAt μ v Δ n) ^ 256 * .ofReal (1 + 16000 * wave Δ n ^ 2 - 1 / 2 ^ 240) ≤ momentAt μ v (1.3 * Δ ^ 2) Δ n o := by
  have w := wave_le Δ n
  have w2 : wave Δ n ^ 2 ≤ 1 / 2 ^ 60 := by rw [← sq_abs]; nlinarith [abs_nonneg (wave Δ n)]
  have a1 : |128 * wave Δ n| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 128)]; linarith
  have t := place_test μ (v := v) (V := 1.3 * Δ ^ 2) (Δ := Δ) (by positivity) n o (fun z => .ofReal (1 + 128 * wave Δ n * sin (2 * π * ((z - o) / Δ))))
    (a := .ofReal (1 + 128 * wave Δ n ^ 2 - 1 / 2 ^ 250)) (b := .ofReal (1 + 16384 * wave Δ n ^ 2 / 255 + 1 / 2 ^ 250)) (fun x => ?_) fun x => ?_
  · have p : 0 < 1 + 16384 * wave Δ n ^ 2 / 255 + 1 / 2 ^ 250 := by positivity
    refine (ENNReal.mul_le_mul_iff_left (pow_ne_zero 255 (ENNReal.ofReal_pos.2 p).ne') (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).1 (le_trans ?_ t)
    have s := sq_nonneg (wave Δ n)
    rw [mul_pow, mul_assoc, ← ENNReal.ofReal_pow p.le, ← ENNReal.ofReal_pow (p := 1 + 128 * wave Δ n ^ 2 - 1 / 2 ^ 250) (by linarith),
      ← ENNReal.ofReal_mul (by linarith)]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (gain_numbers (sq_nonneg _) w2)) _
  · simp only [Int.cast_add]
    rw [mean_affine _ _ (fun _ => abs_sin_le_one _) (by linarith)]
    have := (abs_le.1 ((abs_mul _ _).le.trans (mul_le_mul a1 (place_wave hΔ o x n) (abs_nonneg _) (by norm_num)))).1
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · refine le_trans (mean_mono _ (g' := fun z : ℤ => .ofReal (1 + 16384 * wave Δ n ^ 2 / 255 +
      256 / 255 * (128 * wave Δ n) * sin (2 * π * ((z - o) / Δ)))) fun z _ => ?_) ?_
    · have s := abs_sin_le_one (2 * π * ((z - o) / Δ))
      have m := abs_le.1 ((abs_mul _ _).le.trans (mul_le_mul a1 s (abs_nonneg _) (by norm_num)))
      have s2 := sin_sq_le_one (2 * π * ((z - o) / Δ))
      have b := rpow_one_add_le_one_add_mul_self (s := 128 * wave Δ n * sin (2 * π * ((z - o) / Δ))) (p := 1 / 255) (by linarith [m.1])
        (by norm_num) (by norm_num)
      rw [ENNReal.ofReal_rpow_of_pos (by linarith [m.1]), show (256 / 255 : ℝ) = 1 + 1 / 255 by norm_num, rpow_add (by linarith [m.1]), rpow_one]
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left b (by linarith [m.1])).trans ?_)
      nlinarith [sq_nonneg (wave Δ n)]
    · have a2 : |256 / 255 * (128 * wave Δ n)| ≤ 1 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 256 / 255)]; linarith
      rw [mean_affine _ _ (fun _ => abs_sin_le_one _) (by nlinarith [sq_nonneg (wave Δ n)])]
      have h := place_wave hΔ o x 0
      simp only [wave, Int.cast_zero, add_zero, zero_div, mul_zero, sin_zero, sub_zero] at h
      have := (abs_le.1 ((abs_mul _ _).le.trans (mul_le_mul a2 h (abs_nonneg _) zero_le_one))).2
      exact ENNReal.ofReal_le_ofReal (by linarith)

theorem wave_sq {Δ : ℝ} (d0 : 5498 ≤ Δ) (d1 : Δ ≤ 5627) {n : ℤ} (hn : |n| ≤ 196) : bits 74.05 * (38 / 5627 ^ 2 * n ^ 2) ≤ wave Δ n ^ 2 := by
  have one (y : ℝ) (y0 : 0 ≤ y) (y1 : y ≤ 0.036) : 38 * y ^ 2 ≤ sin (2 * π * y) ^ 2 := by
    have p0 := pi_gt_d4; have p1 := pi_lt_d4
    rcases y0.eq_or_lt with rfl | y0
    · simp
    have := sin_gt_sub_cube (x := 2 * π * y) (by positivity)
    have h1 : 6.283 * y ≤ 2 * π * y := by nlinarith
    have h2 : 2 * π * y ≤ 0.2262 := by nlinarith
    have h3 : 6.2 * y ≤ sin (2 * π * y) := by
      generalize 2 * π * y = x at this h1 h2
      have : x ^ 2 ≤ 0.0512 := by nlinarith
      nlinarith
    nlinarith
  have a : |(n : ℝ)| ≤ 196 := by exact_mod_cast hn
  have b := one (|(n : ℝ)| / Δ) (by positivity) (by rw [div_le_iff₀ (by linarith)]; linarith)
  have c : sin (2 * π * (|(n : ℝ)| / Δ)) ^ 2 = sin (2 * π * (n / Δ)) ^ 2 := by
    rcases abs_choice (n : ℝ) with h | h <;> rw [h]
    rw [neg_div, mul_neg, sin_neg, neg_sq]
  rw [div_pow, sq_abs, c] at b
  rw [wave, mul_pow]
  refine mul_le_mul le_damping (le_trans ?_ b) (by positivity) (sq_nonneg _)
  rw [div_mul_eq_mul_div, mul_div_assoc]; gcongr

variable (r : Row) (ν : Pair) (o : Vec 5 ℝ × Vec 6 ℝ)
/-- `smoothed`, with the variance `V` on the narrow part. -/
def smoothedBy (V : ℝ) (x : Pair) : PMF Pair :=
  indep₂ (fun i => gauss √r.smooth₁ (r.step₁ * x.1 i + o.1 i)) fun i => gauss √V (r.step₂ * x.2 i + o.2 i)
/-- The moment of Lemma 6 under this noise. -/
def momentBy (V : ℝ) : ℝ≥0∞ := ∑' z, (mean r.table fun x => .ofReal (exp (logRatio r ν x)) * smoothedBy r o V x (z - ν)) ^ (256 : ℝ) /
  (mean r.table fun x => smoothedBy r o V x z) ^ (255 : ℝ)
theorem momentBy_true : momentBy r ν o r.smooth₂ = ∑' z, tiltedMass r ν o z ^ (256 : ℝ) / plainMass r o z ^ (255 : ℝ) := by
  have e : smoothedBy r o r.smooth₂ = smoothed r o := funext fun x => by rw [smoothedBy, smoothed]
  unfold momentBy
  rw [e]
  exact tsum_congr fun z => by rw [tiltedMass, plainMass]
theorem momentBy_eq (V : ℝ) : momentBy r ν o V = (∏ i, momentAt (Row.signed r.wideMasses) r.v₁ r.smooth₁ r.step₁ (ν.1 i) (o.1 i)) *
    ∏ i, momentAt (Row.signed r.narrowMasses) r.v₂ V r.step₂ (ν.2 i) (o.2 i) := by
  have e := exp_logRatio r ν (s := 1)
  simp only [one_mul] at e
  have a (z : Pair) : (mean r.table fun x => smoothedBy r o V x z) = (∏ i, plainAt (Row.signed r.wideMasses) r.smooth₁ r.step₁ (o.1 i) (z.1 i)) *
      ∏ i, plainAt (Row.signed r.narrowMasses) V r.step₂ (o.2 i) (z.2 i) := by
    simp only [smoothedBy, indep₂_apply, plainAt]
    exact mean_table_prod r (fun i x => gauss √r.smooth₁ (r.step₁ * x + o.1 i) (z.1 i)) fun i x => gauss √V (r.step₂ * x + o.2 i) (z.2 i)
  have b (z : Pair) : (mean r.table fun x => .ofReal (exp (logRatio r ν x)) * smoothedBy r o V x (z - ν)) =
      (∏ i, tiltedAt (Row.signed r.wideMasses) r.v₁ r.smooth₁ r.step₁ (ν.1 i) (o.1 i) (z.1 i)) *
        ∏ i, tiltedAt (Row.signed r.narrowMasses) r.v₂ V r.step₂ (ν.2 i) (o.2 i) (z.2 i) := by
    simp only [tiltedAt]
    rw [← mean_table_prod r (fun i x => .ofReal (exp (ratioAt r.v₁ r.step₁ (ν.1 i) x)) * gauss √r.smooth₁ (r.step₁ * x + o.1 i) (z.1 i - ν.1 i))
      fun i x => .ofReal (exp (ratioAt r.v₂ r.step₂ (ν.2 i) x)) * gauss √V (r.step₂ * x + o.2 i) (z.2 i - ν.2 i)]
    refine mean_congr _ fun x _ => ?_
    rw [e, smoothedBy, indep₂_apply, prod_mul_distrib, prod_mul_distrib]
    exact mul_mul_mul_comm ..
  simp only [momentBy, a, b, momentAt]
  rw [tsum_pair (fun z : Vec 5 ℤ => ∏ i, tiltedAt (Row.signed r.wideMasses) r.v₁ r.smooth₁ r.step₁ (ν.1 i) (o.1 i) (z i))
      (fun z => ∏ i, plainAt (Row.signed r.wideMasses) r.smooth₁ r.step₁ (o.1 i) (z i))
      (fun z : Vec 6 ℤ => ∏ i, tiltedAt (Row.signed r.narrowMasses) r.v₂ V r.step₂ (ν.2 i) (o.2 i) (z i))
      (fun z => ∏ i, plainAt (Row.signed r.narrowMasses) V r.step₂ (o.2 i) (z i))
      (fun _ => ENNReal.prod_ne_top fun _ _ => plainAt_ne_top _ _ _ _ _) (fun _ => ENNReal.prod_ne_top fun _ _ => plainAt_ne_top _ _ _ _ _),
    tsum_ratio (fun i => tiltedAt (Row.signed r.wideMasses) r.v₁ r.smooth₁ r.step₁ (ν.1 i) (o.1 i))
      (fun i => plainAt (Row.signed r.wideMasses) r.smooth₁ r.step₁ (o.1 i)) fun _ _ => plainAt_ne_top _ _ _ _ _,
    tsum_ratio (fun i => tiltedAt (Row.signed r.narrowMasses) r.v₂ V r.step₂ (ν.2 i) (o.2 i))
      (fun i => plainAt (Row.signed r.narrowMasses) V r.step₂ (o.2 i)) fun _ _ => plainAt_ne_top _ _ _ _ _]

theorem last_numbers {N M S₁ S₂ W : ℝ} (hN : |N - 1| ≤ 1 / 2 ^ 52) (hM : 1 + 256 * (N - 1) ≤ M) (s0 : 49 ≤ S₂) (s1 : S₁ ≤ 2 * S₂)
    (hW : bits 74.05 * (38 / 5627 ^ 2 * S₂) ≤ W) :
    1 + 256 * (N - 1) + (bits 82.7 * S₁ + bits 81 * S₂ + bits 80) < M * ((1 + 16000 * W) * (1 - 1 / 2 ^ 229)) := by
  have n := abs_le.1 hN
  have e80 : bits 80 = 2 / 2 ^ 81 := by rw [show bits 80 = 1 / 2 ^ 80 by simpa using MoulinCores.bits_natCast 80]; norm_num
  have e81 : bits 81 = 1 / 2 ^ 81 := by simpa using MoulinCores.bits_natCast 81
  have e82 : bits 82.7 ≤ 0.31 / 2 ^ 81 := by
    have : bits 1.7 ≤ 0.31 := by
      refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by norm_num) ?_
      rw [MoulinCores.Threshold.bits_pow, show (1.7 : ℝ) * (10 : ℕ) = (17 : ℕ) by norm_num, MoulinCores.bits_natCast]; norm_num
    rw [show (82.7 : ℝ) = 1.7 + 81 by norm_num, bits_add, e81]; linarith
  have e74 : 123 / 2 ^ 81 ≤ bits 74.05 := by
    have : bits 6.95 ≤ 1 / 123 := by
      refine le_of_pow_le_pow_left₀ (n := 20) (by norm_num) (by norm_num) ?_
      rw [MoulinCores.Threshold.bits_pow, show (6.95 : ℝ) * (20 : ℕ) = (139 : ℕ) by norm_num, MoulinCores.bits_natCast]; norm_num
    rw [show (81 : ℝ) = 6.95 + 74.05 by norm_num, bits_add] at e81
    nlinarith [MoulinCores.bits_pos 74.05]
  have p := MoulinCores.bits_pos 82.7
  have w : 2.3 / 2 ^ 81 * S₂ ≤ 16000 * W := by nlinarith
  have x : bits 82.7 * S₁ ≤ 0.62 / 2 ^ 81 * S₂ := by nlinarith
  have m : (1 + 256 * (N - 1)) * ((1 + 2.3 / 2 ^ 81 * S₂) * (1 - 1 / 2 ^ 229)) ≤ M * ((1 + 16000 * W) * (1 - 1 / 2 ^ 229)) :=
    mul_le_mul hM (mul_le_mul_of_nonneg_right (by linarith) (by norm_num)) (mul_nonneg (by positivity) (by norm_num)) (by linarith)
  refine lt_of_lt_of_le ?_ m
  rw [e80, e81]
  nlinarith
theorem prod_gain {ι : Type} [Fintype ι] (card : Fintype.card ι = 1536) (b : ι → ℝ) (b0 : ∀ i, 0 ≤ b i) :
    (1 + 16000 * ∑ i, b i) * (1 - 1 / 2 ^ 229) ≤ ∏ i, (1 + 16000 * b i - 1 / 2 ^ 240) := by
  refine le_trans ?_ (prod_le_prod₀ (f := fun i => (1 + 16000 * b i) * (1 + -(1 / 2 ^ 240))) (fun i _ => mul_nonneg (by linarith [b0 i]) (by norm_num))
    fun i _ => by linarith [b0 i])
  rw [prod_mul_distrib, prod_const, card_univ, card, mul_sum]
  exact mul_le_mul (one_add_sum_le _ _ fun i => by linarith [b0 i]) (le_trans (by norm_num) (one_add_mul_le_pow (by norm_num) 1536)) (by norm_num)
    (prod_nonneg fun i _ => by linarith [b0 i])

/-- **Control.** Let the noise that smooths the narrow part have the variance `1.3 Δ₂²` in place of `V_s,2`. On each row, for each offset and each short shift with
`49 ≤ ‖ν₂‖²` and `‖ν₁‖² ≤ 2 ‖ν₂‖²`, the moment of order 256 passes the bound of Lemma 6 with the excess of this shift.
It is not shown to pass that bound with the cap `2^-59.4` as the excess. -/
theorem smoothing_needed {ν : Pair} (hν : ShortShift ν) (h₂ : 49 ≤ ∑ i, ν.2 i ^ 2) (h₁ : ∑ i, ν.1 i ^ 2 ≤ 2 * ∑ i, ν.2 i ^ 2) :
    .ofReal (1 + 256 * (tiltTotal r ν - 1) + excess ν) < momentBy r ν o (1.3 * r.step₂ ^ 2) := by
  have d0 := (step_ge r).2
  have d1 : r.step₂ ≤ 5627 := by cases r <;> norm_num [Row.step₂, Row.k₂, Row.n]
  have v1 : 0 < r.smooth₁ := by have := step₁_pos r; cases r <;> simp only [Row.smooth₁] <;> positivity
  have tot (μ : PMF ℤ) (v Δ n) : 0 ≤ totalAt μ v Δ n := ENNReal.toReal_nonneg
  have sq (i) := sq_nonneg (wave r.step₂ (ν.2 i))
  have N0 : 0 < tiltTotal r ν := by linarith [(abs_le.1 (tilt_near r hν)).1]
  have num := last_numbers (W := ∑ i, wave r.step₂ (ν.2 i) ^ 2) (tilt_near r hν) (M := tiltTotal r ν ^ 256)
    (by simpa using one_add_mul_le_pow (a := tiltTotal r ν - 1) (by linarith) 256) (by exact_mod_cast h₂) (S₁ := (∑ i, ν.1 i ^ 2 : ℤ)) (S₂ := (∑ i, ν.2 i ^ 2 : ℤ))
    (by exact_mod_cast h₁) (by
      rw [Int.cast_sum, mul_sum, mul_sum]
      exact sum_le_sum fun i _ => by rw [Int.cast_pow]; exact wave_sq d0 d1 (by exact_mod_cast size_le_iff_abs.1 hν.2.2 i))
  have W0 := sum_nonneg fun i (_ : i ∈ univ) => sq i
  refine ((ENNReal.ofReal_lt_ofReal_iff (mul_pos (pow_pos N0 _) (mul_pos (by linarith) (by norm_num)))).2 num).trans_le ?_
  rw [momentBy_eq]
  refine le_trans ?_ (mul_le_mul' (prod_le_prod' fun i _ => place_plain _ v1 _ _) (prod_le_prod' fun i _ => place_gain _ d0 _ _))
  rw [prod_mul_distrib, prod_pow, prod_pow, ← mul_assoc (_ ^ 256 : ℝ≥0∞), ← mul_pow, ← ENNReal.ofReal_prod_of_nonneg fun _ _ => tot _ _ _ _,
    ← ENNReal.ofReal_prod_of_nonneg fun _ _ => tot _ _ _ _, ← ENNReal.ofReal_mul (prod_nonneg fun _ _ => tot _ _ _ _), ← tiltTotal_eq,
    ← ENNReal.ofReal_pow N0.le, ← ENNReal.ofReal_prod_of_nonneg fun i _ => by linarith [sq i], ← ENNReal.ofReal_mul (pow_pos N0 _).le]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (prod_gain (Fintype.card_fin _) _ sq) (pow_pos N0 _).le)
/-- **Witness.** The shift of a short key that passes its test, under a fit challenge of 49 signs, meets these premises. -/
theorem smoothing_met : size alignedKey.1 ≤ 4 ∧ size alignedKey.2 ≤ 4 ∧ KeyTest alignedKey ∧ Fit edgeChallenge ∧ let ν := shift edgeChallenge alignedKey
    ShortShift ν ∧ 49 ≤ ∑ i, ν.2 i ^ 2 ∧ ∑ i, ν.1 i ^ 2 ≤ 2 * ∑ i, ν.2 i ^ 2 := by
  obtain ⟨a, b, k, f, -, sh, w⟩ := near_limit
  have z : scale edgeChallenge (0 : Vec 6 ℤ) = 0 := funext fun i => by simp [scale, ringMul]
  have first := weighted_eq edgeChallenge (alignedKey.1, 0)
  have none : sums (polys (0 : Vec 6 ℤ)) = List.replicate 128 0 := by decide +kernel
  rw [edge_eq, edge_autos, aligned_eq.1, first_sums, none] at first
  simp only [weighted, shift, z, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, mul_zero, add_zero] at first w
  have small : ∑ i, scale edgeChallenge alignedKey.1 i ^ 2 ≤ 1000000 := by rw [first]; decide +kernel
  refine ⟨a, b, k, f, sh, ?_, ?_⟩ <;> simp only [shift] <;> omega

end MoulinTables.Witness
