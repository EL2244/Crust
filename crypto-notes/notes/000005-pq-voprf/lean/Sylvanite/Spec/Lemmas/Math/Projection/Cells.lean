import Sylvanite.Spec.Lemmas.Math.Projection.Theta
/-! # Upper bounds on the one-coordinate sum, for middle, large and small coordinates -/

namespace Sylvanite.Math.Projection
open Real Finset

private theorem hasSum_of_eq {ι : Type*} {f g : ι → ℝ} {a : ℝ} (h : HasSum f a)
    (e : ∀ i, g i = f i) : HasSum g a := (funext e : g = f) ▸ h

private theorem geo_bound {t c c' w d : ℝ} (ht : 0 < t) (hc : 0 < c) (hcc : c ≤ c')
    (hd : 0 ≤ d) (hw : d ≤ w) :
    ∃ S, HasSum (fun n : ℕ => exp (-t * (w + n * c') ^ 2)) S ∧
      S ≤ exp (-t * d ^ 2) / (1 - exp (-t * c ^ 2)) := by
  have he : exp (-t * c ^ 2) < 1 := exp_lt_one_iff.2 (by nlinarith [mul_pos ht (pow_pos hc 2)])
  have hg := (hasSum_geometric_of_lt_one (exp_pos (-t * c ^ 2)).le he).mul_left (exp (-t * d ^ 2))
  have hle : ∀ n : ℕ, exp (-t * (w + n * c') ^ 2) ≤ exp (-t * d ^ 2) * exp (-t * c ^ 2) ^ n := by
    intro n
    rw [← exp_nat_mul, ← exp_add]
    apply exp_le_exp.2
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by norm_num) n
    have h1 : d + n * c ≤ w + n * c' := by gcongr
    have h2 : (d + n * c) ^ 2 ≤ (w + n * c') ^ 2 := by gcongr
    have h3 : d ^ 2 + n * c ^ 2 ≤ (d + n * c) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hnn (sq_nonneg c), mul_nonneg hd (mul_nonneg hn hc.le)]
    nlinarith
  have hs := Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) hle hg.summable
  exact ⟨_, hs.hasSum, by rw [div_eq_mul_inv]; exact hasSum_le hle hs.hasSum hg⟩

theorem theta_le_thUp {t c c' v a d : ℝ} (ht : 0 < t) (hc : 0 < c) (hcc : c ≤ c')
    (ha : 0 ≤ a) (hav : a ≤ v) (hd : 0 ≤ d) (hdv : d ≤ c' - v) :
    theta t c' v ≤ thUp t c a d := by
  have hc' : 0 < c' := hc.trans_le hcc
  obtain ⟨S1, h1, b1⟩ := geo_bound (w := v + c') (d := c) ht hc hcc hc.le (by linarith)
  obtain ⟨S2, h2, b2⟩ := geo_bound (w := c' - v) (d := d) ht hc hcc hd hdv
  have h := HasSum.of_add_one_of_neg_add_one (f := fun j : ℤ => exp (-t * (v + j * c') ^ 2))
    (hasSum_of_eq h1 fun n => by push_cast; congr 1; ring)
    (hasSum_of_eq h2 fun n => by push_cast; congr 1; ring)
  rw [theta, h.tsum_eq, thUp, add_div]
  have : exp (-t * (v + ((0 : ℤ) : ℝ) * c') ^ 2) ≤ exp (-t * a ^ 2) := by
    apply exp_le_exp.2
    have : a ^ 2 ≤ v ^ 2 := by gcongr
    simp only [Int.cast_zero, zero_mul, add_zero]
    nlinarith
  exact (add_le_add (add_le_add b1 this) b2).trans (le_of_eq (by ring))

theorem theta_zero_le {t c c' : ℝ} (ht : 0 < t) (hc : 0 < c) (hcc : c ≤ c') :
    theta t c' 0 ≤ thUp t c 0 c :=
  theta_le_thUp ht hc hcc le_rfl le_rfl hc.le (by linarith)

theorem theta_le_thCell {t c c' u ua ub : ℝ} (ht : 0 < t) (hc : 0 < c) (hcc : c ≤ c')
    (ha : 0 ≤ ua) (hau : ua ≤ u) (hub : u ≤ ub) (k : ℤ) :
    theta t c' (u * k) ≤ thCell t c ua ub k.natAbs := by
  have hc' : 0 < c' := hc.trans_le hcc
  have e : theta t c' (u * k) = theta t c' (u * (k.natAbs : ℕ)) := by
    rcases Int.natAbs_eq k with h | h
    · conv_lhs => rw [h]
      simp only [Int.cast_natCast]
    · conv_lhs => rw [h]
      simp only [Int.cast_neg, Int.cast_natCast, mul_neg, theta_neg ht hc']
  rw [e, thCell]
  have hk : (0 : ℝ) ≤ (k.natAbs : ℕ) := Nat.cast_nonneg _
  split_ifs with h
  · refine theta_le_thUp ht hc hcc (by positivity) (by gcongr) (by linarith) ?_
    have : u * (k.natAbs : ℕ) ≤ ub * (k.natAbs : ℕ) := by gcongr
    linarith
  · exact (theta_le_theta_zero ht hc' _).trans (theta_zero_le ht hc hcc)

theorem cos_sq_pow (x : ℝ) (n : ℕ) :
    (cos x ^ 2) ^ n =
      (∑ i ∈ range (2 * n + 1), ((2 * n).choose i : ℝ) * cos (2 * x * (((i : ℤ) - n : ℤ) : ℝ))) / 4 ^ n := by
  have h : ((2 * cos x : ℝ) : ℂ) ^ (2 * n) = ∑ i ∈ range (2 * n + 1),
      (((2 * n).choose i : ℝ) : ℂ) *
        Complex.exp (((2 * x * (((i : ℤ) - n : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_ofNat, Complex.two_cos, add_pow]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ 2 * n := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, mul_comm,
      Nat.cast_sub hi']
    push_cast
    congr 2
    ring
  have h2 := congrArg Complex.re h
  rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.re_sum] at h2
  simp only [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h2
  rw [← h2, eq_div_iff (by positivity), pow_mul, ← mul_pow]
  congr 1
  ring

theorem hasSum_coef_cos_pow {t c : ℝ} (ht : 0 < t) (hc : 0 < c) (u : ℝ) (n : ℕ) :
    HasSum (fun m : ℤ => coef t c m * (cos (π * m * u / c) ^ 2) ^ n)
      ((∑ i ∈ range (2 * n + 1),
        ((2 * n).choose i : ℝ) * theta t c (u * (((i : ℤ) - n : ℤ) : ℝ))) / 4 ^ n) := by
  have h := (hasSum_sum (s := range (2 * n + 1)) fun i _ =>
    (hasSum_theta ht hc (u * (((i : ℤ) - n : ℤ) : ℝ))).mul_left ((2 * n).choose i : ℝ)).div_const
      (4 ^ n)
  refine hasSum_of_eq h fun m => ?_
  rw [cos_sq_pow, ← mul_div_assoc, mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm]
  congr 3
  ring

private theorem mean_le_aCell {t c c' u ua ub : ℝ} (ht : 0 < t) (hc : 0 < c) (hcc : c ≤ c')
    (ha : 0 ≤ ua) (hau : ua ≤ u) (hub : u ≤ ub) (n : ℕ) :
    (∑ i ∈ range (2 * n + 1),
        ((2 * n).choose i : ℝ) * theta t c' (u * (((i : ℤ) - n : ℤ) : ℝ))) / 4 ^ n
      ≤ aCell t c ua ub n := by
  unfold aCell
  gcongr with i _
  exact theta_le_thCell ht hc hcc ha hau hub _

theorem summable_gsum {t c p : ℝ} (ht : 0 < t) (hc : 0 < c) (hp : 0 ≤ p) (u : ℝ) :
    Summable fun m : ℤ => coef t c m * (cos (π * m * u / c) ^ 2) ^ p :=
  summable_coef_mul ht hc fun _ => by
    rw [abs_of_nonneg (rpow_nonneg (sq_nonneg _) _)]
    exact rpow_le_one (sq_nonneg _) (cos_sq_le_one _) hp

private theorem rpow_le_mix {x p f : ℝ} {n : ℕ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (hf0 : 0 ≤ f)
    (hf1 : f ≤ 1) (hp : n + f ≤ p) : x ^ p ≤ (1 - f) * x ^ n + f * x ^ (n + 1) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hb := rpow_one_add_le_one_add_mul_self (s := x - 1) (by linarith) hf0 hf1
  rw [add_sub_cancel] at hb
  calc x ^ p ≤ x ^ ((n : ℝ) + f) := rpow_le_rpow_of_exponent_ge' h0 h1 (by linarith) hp
    _ = x ^ n * x ^ f := by rw [rpow_add_of_nonneg h0 hn hf0, rpow_natCast]
    _ ≤ x ^ n * (1 + f * (x - 1)) := by gcongr
    _ = _ := by ring

theorem gsum_le_cell {t c c' u ua ub p f : ℝ} {n : ℕ} (ht : 0 < t) (hc : 0 < c) (hcc : c ≤ c')
    (ha : 0 ≤ ua) (hau : ua ≤ u) (hub : u ≤ ub) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hp : n + f ≤ p) :
    gsum t c' u p ≤ (1 - f) * aCell t c ua ub n + f * aCell t c ua ub (n + 1) := by
  have hc' : 0 < c' := hc.trans_le hcc
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h := ((hasSum_coef_cos_pow ht hc' u n).mul_left (1 - f)).add
    ((hasSum_coef_cos_pow ht hc' u (n + 1)).mul_left f)
  refine (hasSum_le (fun m => ?_) (summable_gsum ht hc' (by linarith) u).hasSum h).trans ?_
  · have := mul_le_mul_of_nonneg_left
      (rpow_le_mix (sq_nonneg (cos (π * m * u / c'))) (cos_sq_le_one _) hf0 hf1 hp)
      (coef_pos ht hc' m).le
    linarith
  · have h1 : 0 ≤ 1 - f := by linarith
    gcongr <;> exact mean_le_aCell ht hc hcc ha hau hub _

theorem gsum_le_head {t c c' u ua p : ℝ} (ht : 0 < t) (hc : 0 < c) (hcc : c ≤ c')
    (ha : 0 ≤ ua) (hau : ua ≤ u) (hu : u ≤ c' / 2) (hp : 1 ≤ p) :
    gsum t c' u p ≤ (thUp t c 0 c + thUp t c ua (c / 2)) / 2 := by
  have hc' : 0 < c' := hc.trans_le hcc
  have h := ((hasSum_coef ht hc').add (hasSum_theta ht hc' u)).div_const 2
  refine (hasSum_le (fun m => ?_) (summable_gsum ht hc' (by linarith) u).hasSum h).trans ?_
  · have h1 : (cos (π * m * u / c') ^ 2) ^ p ≤ (cos (π * m * u / c') ^ 2) ^ (1 : ℝ) :=
      rpow_le_rpow_of_exponent_ge' (sq_nonneg _) (cos_sq_le_one _) zero_le_one hp
    rw [rpow_one, cos_sq (π * m * u / c'),
      show 2 * (π * m * u / c') = 2 * π * m * u / c' by ring] at h1
    have := mul_le_mul_of_nonneg_left h1 (coef_pos ht hc' m).le
    rw [cos_sq (π * m * u / c'), show 2 * (π * m * u / c') = 2 * π * m * u / c' by ring]
    linarith
  · have := theta_zero_le ht hc hcc
    have := theta_le_thUp (v := u) (a := ua) (d := c / 2) ht hc hcc ha hau (by linarith)
      (by linarith)
    linarith

theorem cos_le_exp {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 2) : cos x ≤ exp (-(x ^ 2 / 2)) := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y => cos y * exp (y ^ 2 / 2))
      (exp (y ^ 2 / 2) * (y * cos y - sin y)) y := by
    intro y
    have := (hasDerivAt_cos y).mul (((hasDerivAt_pow 2 y).div_const 2).exp)
    refine this.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hanti : AntitoneOn (fun y => cos y * exp (y ^ 2 / 2)) (Set.Icc 0 (π / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by fun_prop)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [interior_Icc] at hy
    rw [(hd y).deriv]
    have hcos : 0 < cos y := cos_pos_of_mem_Ioo ⟨by linarith [hy.1, pi_pos], hy.2⟩
    have := le_tan hy.1.le hy.2
    rw [tan_eq_sin_div_cos, le_div_iff₀ hcos] at this
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith)
  have := hanti ⟨le_rfl, by linarith [pi_pos]⟩ ⟨h0, h1⟩ h0
  simp only [cos_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    exp_zero] at this
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
  exact this

theorem cos_sq_le_exp {x : ℝ} (h : |x| ≤ π / 2) : cos x ^ 2 ≤ exp (-x ^ 2) := by
  have h1 := cos_le_exp (abs_nonneg x) h
  have h0 : 0 ≤ cos |x| := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [abs_nonneg x, pi_pos]) h
  rw [sq_abs] at h1
  rw [← cos_abs]
  calc cos |x| ^ 2 ≤ exp (-(x ^ 2 / 2)) ^ 2 := by gcongr
    _ = _ := by rw [← exp_nat_mul]; congr 1; push_cast; ring

private theorem coef_gauss {t c c' γ : ℝ} (ht : 0 < t) (hc : 0 < c) (hcc : c ≤ c')
    (hγ : 0 < 1 + γ * t) :
    ∃ S, HasSum (fun m : ℤ => coef t c' m * exp (-γ * (π * m / c') ^ 2)) S ∧ S ≤ phi t c γ := by
  have hc' : 0 < c' := hc.trans_le hcc
  have ht' : 0 < t / (1 + γ * t) := by positivity
  have hs : 0 < √(1 + γ * t) := sqrt_pos.2 hγ
  refine ⟨theta (t / (1 + γ * t)) c' 0 / √(1 + γ * t), ?_, ?_⟩
  · refine hasSum_of_eq ((hasSum_coef ht' hc').div_const √(1 + γ * t)) fun m => ?_
    unfold coef
    have : π / (t / (1 + γ * t)) = π / t * (1 + γ * t) := by field_simp
    rw [this, sqrt_mul (by have := pi_pos; positivity), mul_assoc, ← exp_add]
    have : -(π * m) ^ 2 / (t / (1 + γ * t) * c' ^ 2)
        = -(π * m) ^ 2 / (t * c' ^ 2) + -γ * (π * m / c') ^ 2 := by field_simp; ring
    rw [this]
    generalize √(1 + γ * t) = r at hs
    field_simp
  · unfold phi
    gcongr
    refine (theta_zero_le ht' hc hcc).trans (le_of_eq ?_)
    have : -(t / (1 + γ * t)) * c ^ 2 = -t * c ^ 2 / (1 + γ * t) := by ring
    unfold thUp
    rw [this]
    simp [two_mul]

theorem gsum_le_tail {t c c' u u0 p β : ℝ} (ht : 0 < t) (hc : 0 < c) (hcc : c ≤ c')
    (hu : 0 < u) (hu0 : u ≤ u0) (hβ : 0 ≤ β) (hβt : β * t < 1) (hp : 1 / u ^ 2 ≤ p) :
    gsum t c' u p ≤ phi t c 1 + phi t c (-β) * exp (-(β * π ^ 2 / (4 * u0 ^ 2))) := by
  have hc' : 0 < c' := hc.trans_le hcc
  have hπ := pi_pos
  have hp0 : 0 ≤ p := le_trans (by positivity) hp
  obtain ⟨S1, h1, b1⟩ := coef_gauss (γ := 1) ht hc hcc (by linarith)
  obtain ⟨S2, h2, b2⟩ := coef_gauss (γ := -β) ht hc hcc (by linarith)
  have h := h1.add (h2.mul_right (exp (-(β * π ^ 2 / (4 * u0 ^ 2)))))
  refine (hasSum_le (fun m => ?_) (summable_gsum ht hc' hp0 u).hasSum h).trans (by gcongr)
  rw [mul_assoc (coef t c' m), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (coef_pos ht hc' m).le
  set y : ℝ := π * m / c' with hy
  have hx : π * m * u / c' = y * u := by rw [hy]; ring
  rw [hx]
  by_cases hm : |y * u| ≤ π / 2
  · have e1 : (cos (y * u) ^ 2) ^ p ≤ exp (-1 * y ^ 2) :=
      calc (cos (y * u) ^ 2) ^ p ≤ exp (-(y * u) ^ 2) ^ p :=
            rpow_le_rpow (sq_nonneg _) (cos_sq_le_exp hm) hp0
        _ = exp (-(y * u) ^ 2 * p) := (exp_mul _ _).symm
        _ ≤ _ := by
            apply exp_le_exp.2
            rw [div_le_iff₀ (by positivity)] at hp
            nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg y)]
    have := mul_pos (exp_pos (- -β * y ^ 2)) (exp_pos (-(β * π ^ 2 / (4 * u0 ^ 2))))
    linarith
  · have e1 : (cos (y * u) ^ 2) ^ p ≤ 1 := rpow_le_one (sq_nonneg _) (cos_sq_le_one _) hp0
    have e2 : 1 ≤ exp (- -β * y ^ 2) * exp (-(β * π ^ 2 / (4 * u0 ^ 2))) := by
      rw [← exp_add]
      apply one_le_exp
      have a1 : (π / 2) ^ 2 ≤ |y * u| ^ 2 := by gcongr; exact (not_le.1 hm).le
      rw [sq_abs] at a1
      have a2 : u ^ 2 ≤ u0 ^ 2 := by gcongr
      have hu0' : 0 < u0 := hu.trans_le hu0
      have a3 : π ^ 2 / (4 * u0 ^ 2) ≤ y ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left a2 (sq_nonneg y)]
      have := mul_le_mul_of_nonneg_left a3 hβ
      rw [mul_div_assoc]
      linarith
    have := exp_pos (-1 * y ^ 2)
    linarith

end Sylvanite.Math.Projection
