import MoulinCores.Witness.Twice
import MoulinCores.Proof.Table.Tilt
import Common.Smoothing.Proof.Character
import Common.Tools.Renyi

/-! # Control: too little noise leaves the grid of the nonce in view

With the variance `1.3 Δ²` in place of `V_s = 1.7 Δ²`, the place of a response between two grid points shows its shift, and the second bound of
Lemma 4 fails. -/
noncomputable section
namespace MoulinCores.Witness
open Common Common.Gauss Finset Real
open scoped ENNReal

theorem delta_hasSum {s : ℝ} (hs : 0 < s) : ∑' k : ℤ, exp (-(2 * π ^ 2 * s ^ 2 * ((k : ℝ) - 0) ^ 2)) = 1 + delta s := by
  have h := theta_poisson hs 0
  have c : 0 < s * √(2 * π) := by positivity
  rw [theta_zero_eq hs, Complex.ofReal_mul, mul_right_inj' (by exact_mod_cast c.ne')] at h
  refine Complex.ofReal_injective ?_
  rw [h, Complex.ofReal_tsum]
  refine tsum_congr fun k => ?_
  push_cast
  congr 1; ring

/-- The mean of a wave under a wide discrete Gaussian. -/
theorem mean_wave {s τ : ℝ} (hs : 6 ≤ s) (t0 : 0 ≤ τ) (t1 : τ ≤ 1 / 2) (u φ : ℝ) :
    |∑' z : ℤ, (gauss s u z).toReal * sin (2 * π * τ * (z - u) + φ) - exp (-(2 * π ^ 2 * s ^ 2 * τ ^ 2)) * sin φ| ≤ 1 / 2 ^ 250 := by
  have s0 : 0 < s := by linarith
  have d0 := delta_nonneg 3
  have d1 : delta 3 ≤ 1 / 2 ^ 255 := delta_three_le.trans (Tests.bits_le 255 (x := 255.2) (by norm_num))
  have c : 0 < s * √(2 * π) := by positivity
  let F (k : ℤ) : ℂ := (exp (-(2 * π ^ 2 * s ^ 2 * ((k : ℝ) - τ) ^ 2)) : ℝ) * Complex.exp (((φ - 2 * π * u * k : ℝ) : ℂ) * Complex.I)
  have nF (k) : ‖F k‖ = exp (-(2 * π ^ 2 * s ^ 2 * ((k : ℝ) - τ) ^ 2)) := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
  have sF : Summable F := .of_norm ((Smoothing.summable_th_dual (v := s ^ 2) (by positivity) τ).congr fun k => (nF k).symm)
  let G (z : ℤ) : ℂ := (Smoothing.N (s ^ 2) (z - u) : ℝ) * Complex.exp (((2 * π * τ * (z - u) + φ : ℝ) : ℂ) * Complex.I)
  have sG : Summable G := .of_norm ((Smoothing.summable_N (v := s ^ 2) (by positivity) u).congr fun z => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (Smoothing.one_N_nonneg ..)])
  have e : ∑' z, G z = ∑' k, F k := by
    have := congrArg (· * Complex.exp (((φ - 2 * π * τ * u : ℝ) : ℂ) * Complex.I)) (Smoothing.one_poisson (v := s ^ 2) (by positivity) u τ)
    simp only [← tsum_mul_right, mul_assoc _ (Complex.exp _), ← Complex.exp_add] at this
    refine (tsum_congr fun z => ?_).trans (this.trans (tsum_congr fun k => ?_)) <;> simp only [F, G] <;> congr 2 <;> push_cast <;> ring
  have rest : ‖∑' k, F k - F 0‖ ≤ delta 3 := by
    have sm := Smoothing.summable_th_dual (v := 3 ^ 2) (by norm_num) 0
    have z := sm.tsum_eq_add_tsum_ite 0
    rw [delta_hasSum (by norm_num)] at z
    rw [sF.tsum_eq_add_tsum_ite 0, add_sub_cancel_left]
    refine tsum_of_norm_bounded (g := fun k : ℤ => if k = 0 then 0 else exp (-(2 * π ^ 2 * 3 ^ 2 * ((k : ℝ) - 0) ^ 2))) ?_ fun k => ?_
    · have sm' : Summable fun k : ℤ => if k = 0 then 0 else exp (-(2 * π ^ 2 * 3 ^ 2 * ((k : ℝ) - 0) ^ 2)) :=
        sm.of_nonneg_of_le (fun k => by split_ifs <;> positivity) fun k => by split_ifs <;> [positivity; exact le_rfl]
      convert sm'.hasSum using 1
      simp only [Int.cast_zero, sub_zero] at z ⊢
      norm_num at z ⊢
      exact z
    · split_ifs with h
      · simp
      · rw [nF]
        refine exp_le_exp.2 (neg_le_neg ?_)
        have : (k : ℝ) ^ 2 ≤ 4 * (k - τ) ^ 2 := by
          rcases lt_or_gt_of_ne h with h | h
          · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
            nlinarith
          · have : (1 : ℝ) ≤ k := by exact_mod_cast h
            nlinarith
        have : 36 * (k - τ) ^ 2 ≤ s ^ 2 * (k - τ) ^ 2 := by gcongr; nlinarith
        nlinarith [sq_nonneg π]
  have im : |∑' z : ℤ, Smoothing.N (s ^ 2) (z - u) * sin (2 * π * τ * (z - u) + φ) - exp (-(2 * π ^ 2 * s ^ 2 * τ ^ 2)) * sin φ| ≤ delta 3 := by
    refine le_trans (le_of_eq ?_) ((Complex.abs_im_le_norm _).trans rest)
    rw [← e, Complex.sub_im, Complex.im_tsum sG]
    simp only [F, G, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Int.cast_zero, mul_zero, sub_zero, zero_sub, neg_sq]
  obtain ⟨lo, hi⟩ := theta_mem (a := 3) (by norm_num) (show 3 ≤ s by linarith) u
  have th := theta_pos s0 u
  have m (z : ℤ) : (gauss s u z).toReal = s * √(2 * π) / theta s u * Smoothing.N (s ^ 2) (z - u) := by
    rw [gauss_apply_real s0.ne', Smoothing.N, rho, sqrt_mul (x := 2 * π) (by positivity) (s ^ 2), sqrt_sq s0.le]; field_simp
  simp only [m, mul_assoc (s * √(2 * π) / theta s u), tsum_mul_left]
  have r0 : 1 - 2 * delta 3 ≤ s * √(2 * π) / theta s u := by rw [le_div_iff₀ th]; nlinarith
  have r1 : s * √(2 * π) / theta s u ≤ 1 + 2 * delta 3 := by rw [div_le_iff₀ th]; nlinarith
  have b : |exp (-(2 * π ^ 2 * s ^ 2 * τ ^ 2)) * sin φ| ≤ 1 := by
    rw [abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_one₀ (exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) (abs_nonneg _) (abs_sin_le_one _)
  generalize s * √(2 * π) / theta s u = ρ at r0 r1
  generalize exp (-(2 * π ^ 2 * s ^ 2 * τ ^ 2)) * sin φ = a at im b
  generalize ∑' z : ℤ, Smoothing.N (s ^ 2) (z - u) * sin (2 * π * τ * (z - u) + φ) = A at im
  rw [abs_le] at im b ⊢
  constructor <;> nlinarith

theorem mean_affine (p : PMF ℤ) (f : ℤ → ℝ) (hf : ∀ z, |f z| ≤ 1) {a b : ℝ} (h : |b| ≤ a) :
    mean p (fun z => .ofReal (a + b * f z)) = .ofReal (a + b * ∑' z, (p z).toReal * f z) := by
  have s1 : Summable fun z => (p z).toReal := ENNReal.summable_toReal p.tsum_coe_ne_top
  have s2 : Summable fun z => (p z).toReal * f z := .of_norm_bounded s1 fun z => by
    rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hf z)
  have pos (z) : 0 ≤ a + b * f z := by
    have : |b * f z| ≤ a := by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hf z)).trans h
    linarith [(abs_le.1 this).1]
  have one : ∑' z, (p z).toReal = 1 := by rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]
  have : a + b * ∑' z, (p z).toReal * f z = ∑' z, (p z).toReal * (a + b * f z) := by
    simp only [mul_add, mul_left_comm _ b]
    rw [(s1.mul_right a).tsum_add (s2.mul_left b), tsum_mul_right, tsum_mul_left, one, one_mul]
  rw [this, ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg ENNReal.toReal_nonneg (pos z))
    (by simp only [mul_add, mul_left_comm _ b]; exact (s1.mul_right a).add (s2.mul_left b))]
  exact tsum_congr fun z => by rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top z)]

theorem sum_sq_le {β : Type} (T I g : β → ℝ≥0∞) (h0 : ∀ b, I b ≠ 0) (h1 : ∀ b, I b ≠ ⊤) :
    (∑' b, T b * g b) ^ 2 ≤ (∑' b, T b ^ (2 : ℝ) / I b ^ (2 - 1 : ℝ)) * ∑' b, I b * g b ^ 2 := by
  have h := holder (fun b => T b ^ (2 : ℝ) / I b ^ (2 - 1 : ℝ)) (fun b => I b * g b ^ 2) (θ := 1 / 2) (by norm_num) (by norm_num)
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at h
  refine (pow_le_pow_left' (le_trans (le_of_eq (tsum_congr fun b => ?_)) h) 2).trans_eq ?_
  · rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), show (2 - 1 : ℝ) = 1 by norm_num, ENNReal.rpow_one, ← mul_assoc,
      ENNReal.div_mul_cancel (h0 b) (h1 b), ENNReal.rpow_two, ← mul_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  · rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num

theorem le_damping : bits 74.05 ≤ exp (-(2 * π ^ 2 * 1.3)) ^ 2 := by
  have p0 := pi_gt_d4; have p1 := pi_lt_d4
  rw [← exp_nat_mul]; exact bits_le_exp (by norm_num) (by push_cast; nlinarith)
theorem sin_sq_ge (y : ℝ) (y0 : 0 ≤ y) (y1 : y ≤ 0.01) : 39 * y ^ 2 ≤ sin (2 * π * y) ^ 2 := by
  have p0 := pi_gt_d4; have p1 := pi_lt_d4
  rcases y0.eq_or_lt with rfl | y0
  · simp
  have := sin_gt_sub_cube (x := 2 * π * y) (by positivity)
  have h1 : 6.283 * y ≤ 2 * π * y := by nlinarith
  have h2 : 2 * π * y ≤ 0.063 := by nlinarith
  have h3 : 6.27 * y ≤ sin (2 * π * y) := by
    generalize 2 * π * y = x at this h1 h2
    have : x ^ 2 ≤ 0.004 := by nlinarith
    nlinarith
  nlinarith

section Masses
variable (v : ℝ) (k : ℕ) (ν : Vec 5 ℤ) (o : Vec 5 ℝ)
/-- `smoothed`, with the variance `v Δ²`. -/
def smoothedBy (x : Vec 5 ℤ) : PMF (Vec 5 ℤ) := each _ fun i => gauss √(v * stepSize k ^ 2) (stepSize k * x i + o i)
/-- `plainMass`, with the variance `v Δ²`. -/
def plainBy (z : Vec 5 ℤ) : ℝ≥0∞ := mean table fun x => smoothedBy v k o x z
/-- `tiltedMass`, with the variance `v Δ²`. -/
def tiltedBy (z : Vec 5 ℤ) : ℝ≥0∞ := mean table fun x => .ofReal (exp (logRatio k ν x)) * smoothedBy v k o x (z - ν)
theorem by_eq : plainBy 1.7 k o = plainMass k o ∧ tiltedBy 1.7 k ν o = tiltedMass k ν o := by
  have e : smoothedBy 1.7 k o = smoothed k o := funext fun x => by rw [smoothedBy, smoothed, smoothing]
  constructor <;> funext z
  · rw [plainBy, plainMass, e]
  · rw [tiltedBy, tiltedMass, e]
/-- The mean of the wave at place `i` of a shifted response. -/
def wave (i : Fin (5 * 256)) : ℝ := exp (-(2 * π ^ 2 * 1.3)) * sin (2 * π * (ν i / stepSize k))
/-- The test function. -/
def comb (z : Vec 5 ℤ) : ℝ≥0∞ := ∏ i, .ofReal (1 + wave k ν i * sin (2 * π * ((z i - o i) / stepSize k)))
theorem wave_le (i) : |wave k ν i| ≤ 1 := by
  rw [wave, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_one₀ (exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) (abs_nonneg _) (abs_sin_le_one _)
variable {k}
theorem place_wave (hk : Scale k) (u : ℝ) (x n : ℤ) : |∑' z : ℤ, (gauss √(1.3 * stepSize k ^ 2) (stepSize k * x + u) z).toReal *
    sin (2 * π * ((z + n - u) / stepSize k)) - exp (-(2 * π ^ 2 * 1.3)) * sin (2 * π * (n / stepSize k))| ≤ 1 / 2 ^ 250 := by
  have s0 := (step_mem hk).1
  have h := mean_wave (s := √(1.3 * stepSize k ^ 2)) (τ := 1 / stepSize k) (le_sqrt_of_sq_le (by nlinarith)) (by positivity)
    (one_div_le_one_div_of_le (by norm_num) (by linarith)) (stepSize k * x + u) (2 * π * (n / stepSize k))
  rw [sq_sqrt (by positivity), show 2 * π ^ 2 * (1.3 * stepSize k ^ 2) * (1 / stepSize k) ^ 2 = 2 * π ^ 2 * 1.3 by field_simp] at h
  convert h using 5 with z
  rw [← sin_sub_int_mul_two_pi _ x]
  exact congrArg (fun y => _ * sin y) (by field_simp; ring)
theorem comb_shifted (hk : Scale k) (x : Vec 5 ℤ) :
    ∏ i, .ofReal (1 + wave k ν i ^ 2 - 1 / 2 ^ 250) ≤ mean (smoothedBy 1.3 k o x) fun z => comb k ν o (z + ν) := by
  simp only [comb, smoothedBy, Pi.add_apply, Int.cast_add]
  rw [mean_each_prod _ fun i (z : ℤ) => .ofReal (1 + wave k ν i * sin (2 * π * ((z + ν i - o i) / stepSize k)))]
  refine prod_le_prod' fun i _ => ?_
  rw [mean_affine _ _ (fun _ => abs_sin_le_one _) (wave_le k ν i)]
  have h := place_wave hk (o i) (x i) (ν i)
  have w := wave_le k ν i
  rw [← wave] at h
  refine ENNReal.ofReal_le_ofReal ?_
  have := (abs_le.1 ((abs_mul _ _).le.trans (mul_le_mul w h (abs_nonneg _) zero_le_one))).1
  linarith
theorem comb_plain (hk : Scale k) (x : Vec 5 ℤ) :
    mean (smoothedBy 1.3 k o x) (fun z => comb k ν o z ^ 2) ≤ ∏ i, .ofReal (1 + wave k ν i ^ 2 + 2 / 2 ^ 250) := by
  simp only [comb, smoothedBy, ← prod_pow]
  rw [mean_each_prod _ fun i (z : ℤ) => ENNReal.ofReal (1 + wave k ν i * sin (2 * π * ((z - o i) / stepSize k))) ^ 2]
  refine prod_le_prod' fun i _ => ?_
  have w := wave_le k ν i
  refine le_trans (mean_mono _ (g' := fun z : ℤ => .ofReal (1 + wave k ν i ^ 2 + 2 * wave k ν i * sin (2 * π * ((z - o i) / stepSize k))))
    fun z _ => ?_) ?_
  · have s := abs_sin_le_one (2 * π * ((z - o i) / stepSize k))
    have m := (abs_le.1 ((abs_mul _ _).le.trans (mul_le_one₀ w (abs_nonneg _) s))).1
    have s2 := sin_sq_le_one (2 * π * ((z - o i) / stepSize k))
    rw [← ENNReal.ofReal_pow (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (wave k ν i)])
  · rw [mean_affine _ _ (fun _ => abs_sin_le_one _) (by rw [abs_mul, abs_two]; nlinarith [sq_nonneg (|wave k ν i| - 1), sq_abs (wave k ν i)])]
    have h := place_wave hk (o i) (x i) 0
    simp only [Int.cast_zero, add_zero, zero_div, mul_zero, sin_zero, sub_zero] at h
    refine ENNReal.ofReal_le_ofReal ?_
    have := (abs_le.1 ((abs_mul _ _).le.trans (mul_le_mul w h (abs_nonneg _) zero_le_one))).2
    linarith
variable {ν}
theorem sum_wave (hk : Scale k) (hν : ShortShift ν) (long : 800 ^ 2 ≤ ∑ i, ν i ^ 2) : 0.026 * bits 74.05 ≤ ∑ i, wave k ν i ^ 2 := by
  obtain ⟨s0, s1⟩ := step_mem hk
  have e := le_damping
  have place (i) : 39 / stepSize k ^ 2 * (ν i : ℝ) ^ 2 ≤ sin (2 * π * (ν i / stepSize k)) ^ 2 := by
    have a : |(ν i : ℝ)| ≤ 196 := by exact_mod_cast size_le_iff_abs.1 hν.2 i
    clear long hν e
    have := sin_sq_ge (|(ν i : ℝ)| / stepSize k) (by positivity) (by rw [div_le_iff₀ (by linarith)]; linarith)
    rw [div_pow, sq_abs] at this
    rcases abs_choice (ν i : ℝ) with h | h <;> rw [h] at this
    · rwa [div_mul_eq_mul_div, mul_div_assoc]
    · rwa [neg_div, mul_neg, sin_neg, neg_sq, ← mul_div_assoc, ← div_mul_eq_mul_div] at this
  have S0 : (800 ^ 2 : ℝ) ≤ ∑ i, (ν i : ℝ) ^ 2 := by exact_mod_cast long
  simp only [wave, mul_pow, ← mul_sum]
  refine le_trans ?_ (mul_le_mul e (sum_le_sum fun i _ => place i) (sum_nonneg fun _ _ => mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _))
  rw [← mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (bits_pos _).le
  clear place long hν
  generalize ∑ i, (ν i : ℝ) ^ 2 = S at S0
  have : stepSize k ^ 2 ≤ 30691 ^ 2 := by gcongr
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
end Masses

theorem one_add_sum_le {ι : Type} (s : Finset ι) (b : ι → ℝ) (h : ∀ i, 0 ≤ b i) : 1 + ∑ i ∈ s, b i ≤ ∏ i ∈ s, (1 + b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi]; nlinarith [h i, sum_nonneg fun j (_ : j ∈ s) => h j]

theorem mean_ne_zero {α : Type} (p : PMF α) (g : α → ℝ≥0∞) (a : α) (ha : a ∈ p.support) (hg : ∀ a, 0 < g a) : mean p g ≠ 0 :=
  fun h => mul_ne_zero ha (hg a).ne' (ENNReal.tsum_eq_zero.1 h a)
theorem smoothedBy_pos {k : ℕ} (hk : Scale k) (o : Vec 5 ℝ) (x z : Vec 5 ℤ) : 0 < smoothedBy 1.3 k o x z := by
  have s0 := (step_mem hk).1
  have s1 : √(1.3 * stepSize k ^ 2) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  rw [smoothedBy, each_apply]
  exact pos_iff_ne_zero.2 (prod_ne_zero_iff.2 fun i _ => (gauss_pos s1 _ _).ne')
theorem mean_mass_ne_top {α β : Type} (p : PMF α) (f : α → PMF β) (z : β) : mean p (fun x => f x z) ≠ ⊤ :=
  mean_ne_top _ fun _ => PMF.coe_le_one _ _
theorem plainBy_mem {k : ℕ} (hk : Scale k) (o : Vec 5 ℝ) (z : Vec 5 ℤ) : plainBy 1.3 k o z ≠ 0 ∧ plainBy 1.3 k o z ≠ ⊤ := by
  rw [plainBy]
  exact ⟨mean_ne_zero table _ _ table.support_nonempty.choose_spec fun x => smoothedBy_pos hk o x z, mean_mass_ne_top table _ z⟩
theorem tsum_shift (p : PMF (Vec 5 ℤ)) (g : Vec 5 ℤ → ℝ≥0∞) (ν : Vec 5 ℤ) : mean p (fun z => g (z + ν)) = ∑' z, p (z - ν) * g z := by
  rw [mean, ← (Equiv.subRight ν).tsum_eq]; simp only [Equiv.subRight_apply, sub_add_cancel]
theorem tsum_mean {α β : Type} (p : PMF α) (f : α → β → ℝ≥0∞) (g : β → ℝ≥0∞) :
    ∑' z, mean p (fun x => f x z) * g z = mean p fun x => ∑' z, f x z * g z := by
  simp only [mean, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm
theorem comb_bound {k : ℕ} (hk : Scale k) (ν : Vec 5 ℤ) (o : Vec 5 ℝ) :
    (.ofReal (tiltTotal k ν) * ∏ i, .ofReal (1 + wave k ν i ^ 2 - 1 / 2 ^ 250)) ^ 2 ≤
      (∑' z, tiltedBy 1.3 k ν o z ^ (2 : ℝ) / plainBy 1.3 k o z ^ (2 - 1 : ℝ)) * ∏ i, .ofReal (1 + wave k ν i ^ 2 + 2 / 2 ^ 250) := by
  refine (pow_le_pow_left' ?_ 2).trans ((sum_sq_le (tiltedBy 1.3 k ν o) (plainBy 1.3 k o) (comb k ν o) (fun z => (plainBy_mem hk o z).1)
    fun z => (plainBy_mem hk o z).2).trans (mul_le_mul_right ?_ _))
  · rw [tiltTotal_eq hk, ← mean_tilt hk, ← mean_mul_const, funext (tiltedBy.eq_1 1.3 k ν o), tsum_mean]
    refine mean_mono _ fun x _ => ?_
    simp only [mul_assoc, ENNReal.tsum_mul_left]
    exact mul_le_mul_right ((comb_shifted ν o hk x).trans_eq (tsum_shift ..)) _
  · rw [funext (plainBy.eq_1 1.3 k o), tsum_mean]
    exact mean_le table fun x _ => comb_plain ν o hk x

theorem comb_numbers {ι : Type} [Fintype ι] (card : Fintype.card ι = 1280) (b : ι → ℝ) (b0 : ∀ i, 0 ≤ b i) {N : ℝ} (N0 : |N - 1| ≤ bits 69.5)
    (sum : 0.026 * bits 74.05 ≤ ∑ i, b i) : ¬ (ENNReal.ofReal N * ∏ i, .ofReal (1 + b i - 1 / 2 ^ 250)) ^ 2 ≤
      .ofReal (1 + 2 * (N - 1) + 2 ^ 2 * bits 81.5) * ∏ i, .ofReal (1 + b i + 2 / 2 ^ 250) := by
  intro all
  rw [abs_le] at N0
  have b69 : bits 69.5 ≤ 1 / 2 ^ 69 := Tests.bits_le 69 (by norm_num)
  have b81 := bits_pos 81.5
  have q (i) : 0 ≤ 1 + b i - 1 / 2 ^ 250 := by linarith [b0 i]
  have q' (i) : 0 < 1 + b i + 2 / 2 ^ 250 := by linarith [b0 i]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => q i, ← ENNReal.ofReal_prod_of_nonneg fun i _ => (q' i).le, ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_pow (mul_nonneg (by linarith) (prod_nonneg fun i _ => q i)), ← ENNReal.ofReal_mul (by linarith),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith) (prod_nonneg fun i _ => (q' i).le)), mul_pow, ← prod_pow] at all
  have place : ∏ i, ((1 + b i + 2 / 2 ^ 250) * ((1 + b i) * (1 - 8 / 2 ^ 250))) ≤ ∏ i, (1 + b i - 1 / 2 ^ 250) ^ 2 :=
    prod_le_prod₀ (fun i _ => by have := b0 i; positivity) fun i _ => by nlinarith [b0 i]
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, card] at place
  have a1 := (add_le_add_right sum 1).trans (one_add_sum_le univ b b0)
  have a2 : 1 + ((1280 : ℕ) : ℝ) * -(8 / 2 ^ 250) ≤ (1 - 8 / 2 ^ 250) ^ 1280 := by
    rw [sub_eq_add_neg]; exact one_add_mul_le_pow (by norm_num) _
  have Q := prod_pos fun i (_ : i ∈ univ) => q' i
  have b5 : bits 81.5 ≤ 0.023 / 4 * bits 74.05 := by
    have : bits 81.5 = bits 7.45 * bits 74.05 := by rw [bits, bits, bits, ← rpow_add two_pos]; norm_num
    rw [this]
    refine mul_le_mul_of_nonneg_right (le_of_pow_le_pow_left₀ (n := 20) (by norm_num) (by norm_num) ?_) (bits_pos _).le
    rw [Threshold.bits_pow, show (7.45 : ℝ) * (20 : ℕ) = (149 : ℕ) by norm_num, Tests.bits_nat]; norm_num
  have b75 : 1 / 2 ^ 75 ≤ bits 74.05 := Tests.le_bits 75 (by norm_num)
  have b74 : bits 74.05 ≤ 1 / 2 ^ 74 := Tests.bits_le 74 (by norm_num)
  generalize ∏ i, (1 + b i + 2 / 2 ^ 250) = X at all place Q
  generalize ∏ i, (1 + b i - 1 / 2 ^ 250) ^ 2 = Y at all place
  generalize ∏ i, (1 + b i) = Z at place a1
  generalize (1 - 8 / 2 ^ 250 : ℝ) ^ 1280 = W at place a2
  generalize bits 74.05 = β at *
  have h1 : 1 + 0.0255 * β ≤ Z * W := by
    refine le_trans ?_ (mul_le_mul a1 a2 (by norm_num) (by linarith))
    push_cast; nlinarith
  have h2 : (2 * N - 1) * (X * (1 + 0.0255 * β)) ≤ N ^ 2 * Y :=
    mul_le_mul (by nlinarith [sq_nonneg (N - 1)]) ((mul_le_mul_of_nonneg_left h1 Q.le).trans place) (by positivity) (sq_nonneg _)
  have h3 : (2 * N - 1) * (1 + 0.0255 * β) ≤ 1 + 2 * (N - 1) + 2 ^ 2 * bits 81.5 :=
    le_of_mul_le_mul_right (by linarith) Q
  nlinarith

/-- **Control.** Let the noise that smooths the grid have the variance `1.3 Δ²` in place of `1.7 Δ²`. For each scale, offset and short shift of length 800
or more, the moment of order 2 passes the second bound of Lemma 4. -/
theorem smoothing_needed {k : ℕ} (hk : Scale k) {ν : Vec 5 ℤ} (hν : ShortShift ν) (long : 800 ^ 2 ≤ ∑ i, ν i ^ 2) (o : Vec 5 ℝ) :
    .ofReal (1 + 2 * (tiltTotal k ν - 1) + 2 ^ 2 * bits 81.5) < ∑' z, tiltedBy 1.3 k ν o z ^ (2 : ℝ) / plainBy 1.3 k o z ^ (2 - 1 : ℝ) :=
  not_le.1 fun n => comb_numbers (Fintype.card_fin _) (fun i => wave k ν i ^ 2) (fun _ => sq_nonneg _) (tiltTotal_near hk hν)
    (sum_wave hk hν long) ((comb_bound hk ν o).trans (mul_le_mul_left n _))

end MoulinCores.Witness
