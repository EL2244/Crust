import Ml87.Pingo.Proof.LiftSize.Angles
import Ml87.Pingo.Proof.LiftSize.Series
import Ml87.Pingo.Proof.Lift.Main
/-! # The program bounds the moment of the five classes -/
noncomputable section
namespace Ml87.Pingo.Lift.Size
open Classical Common Common.Gauss Common.Ladder Finset Real
open scoped ENNReal

/-- Poisson summation with its first three terms kept. -/
theorem theta_cos {s : ℝ} (hs : 0 < s) (u : ℝ) : let κ := exp (-2 * π ^ 2 * s ^ 2)
    |theta s u - s * √(2 * π) * (1 + 2 * κ * cos (2 * π * u) + 2 * κ ^ 4 * cos (2 * (2 * π * u)))| ≤ s * √(2 * π) * (2 * (κ ^ 9 * (1 - κ)⁻¹)) := by
  intro κ
  set F : ℤ → ℂ := fun n => Complex.exp (-π * ((2 * π * s ^ 2 : ℝ) : ℂ) * n ^ 2 + 2 * π * (Complex.I * u) * n) with hF
  have e (n : ℤ) : F n = (exp (-2 * π ^ 2 * s ^ 2 * (n : ℝ) ^ 2) : ℝ) * Complex.exp ((2 * π * u * n : ℝ) * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; simp only [F]; congr 1; push_cast; ring
  have hn (n : ℤ) : ‖F n‖ = exp (-2 * π ^ 2 * s ^ 2 * (n : ℝ) ^ 2) := by
    rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
  have hg := summable_delta hs
  have h1 (n : ℕ) : ‖F ((n : ℤ) + 1)‖ = exp (-2 * π ^ 2 * s ^ 2 * ((n : ℝ) + 1) ^ 2) := by rw [hn]; push_cast; rfl
  have h2 (n : ℕ) : ‖F (-((n : ℤ) + 1))‖ = exp (-2 * π ^ 2 * s ^ 2 * ((n : ℝ) + 1) ^ 2) := by rw [hn]; push_cast; rw [neg_sq]
  have s1 : Summable fun n : ℕ => F ((n : ℤ) + 1) := .of_norm (by simpa only [h1] using hg)
  have s2 : Summable fun n : ℕ => F (-((n : ℤ) + 1)) := .of_norm (by simpa only [h2] using hg)
  have c0 : -2 * π ^ 2 * s ^ 2 < 0 := by have : 0 < 2 * π ^ 2 * s ^ 2 := by positivity
                                         linarith
  have g := (hasSum_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.2 c0)).mul_left (κ ^ 9)
  have t (n : ℕ) : exp (-2 * π ^ 2 * s ^ 2 * (((n + 2 : ℕ) : ℝ) + 1) ^ 2) ≤ κ ^ 9 * κ ^ n := by
    rw [← pow_add, ← exp_nat_mul, mul_comm _ (-2 * π ^ 2 * s ^ 2)]
    refine exp_le_exp.2 (mul_le_mul_of_nonpos_left ?_ c0.le)
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    push_cast; nlinarith
  have b1 := tsum_of_norm_bounded (f := fun n : ℕ => F (((n + 2 : ℕ) : ℤ) + 1)) g fun n => (h1 (n + 2)).le.trans (t n)
  have b2 := tsum_of_norm_bounded (f := fun n : ℕ => F (-(((n + 2 : ℕ) : ℤ) + 1))) g fun n => (h2 (n + 2)).le.trans (t n)
  have two (n : ℕ) : F (n + 1) + F (-(n + 1)) = (2 * κ ^ (n + 1) ^ 2 * cos ((n + 1) * (2 * π * u)) : ℝ) := by
    rw [e, e, ← exp_nat_mul]; push_cast; rw [Complex.cos]; ring_nf
  have hc : 0 < s * √(2 * π) := by positivity
  have all : ((theta s u - s * √(2 * π) * (1 + 2 * κ * cos (2 * π * u) + 2 * κ ^ 4 * cos (2 * (2 * π * u))) : ℝ) : ℂ) = ((s * √(2 * π) : ℝ) : ℂ) *
      (∑' n : ℕ, F (((n + 2 : ℕ) : ℤ) + 1) + ∑' n : ℕ, F (-(((n + 2 : ℕ) : ℤ) + 1))) := by
    have a := two 0; have b := two 1
    norm_num only at a b
    rw [Complex.ofReal_sub, theta_poisson hs u, Complex.ofReal_mul (s * _), Complex.ofReal_add, Complex.ofReal_add, ← b, ← mul_sub]
    rw [pow_one, one_mul] at a
    rw [← a]
    congr 1
    change ∑' n, F n - _ = _
    rw [tsum_of_add_one_of_neg_add_one s1 s2, ← s1.sum_add_tsum_nat_add 2, ← s2.sum_add_tsum_nat_add 2, show F 0 = 1 by simp [F], Complex.ofReal_one]
    norm_num [sum_range_succ]; ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, all, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  exact mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (by linarith)) hc.le
theorem quotient_near {y n s N D : ℝ} (y0 : 0.7 ≤ y) (y1 : y ≤ 1.3) (n0 : 0 < n) (n1 : n ≤ 1 / 10 ^ 9) (s0 : 0 < s) (a1 : s * (y - 2.24 * n) ≤ 5 * N)
    (a2 : 5 * N ≤ s * (y + 2.24 * n)) (b1 : s * (1 - n / 100) ≤ D) (b2 : D ≤ s * (1 + n / 100)) : |5 * (N / D) - y| ≤ 3 * n := by
  have t0 : 0 < D := (mul_pos s0 (by linarith)).trans_le b1
  rw [← mul_div_assoc, abs_le, le_sub_iff_add_le, le_div_iff₀ t0, sub_le_iff_le_add, div_le_iff₀ t0]
  constructor
  · refine (mul_le_mul_of_nonneg_left b2 (by linarith)).trans (le_trans ?_ a1)
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (by nlinarith) s0.le
  · refine a2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left b1 (by linarith)))
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (by nlinarith) s0.le
theorem terms_near {κ k η u : ℝ} (κ0 : 0 < κ) (near : |κ - k| ≤ η) (k0 : 0 ≤ k) (k1 : k + η ≤ 1 / 10) (w : |u| ≤ 1) :
    |1 + 2 * κ * u + 2 * κ ^ 4 * (2 * u ^ 2 - 1) - (1 + 2 * k * u + 2 * k ^ 4 * (2 * u ^ 2 - 1))| ≤ 3 * η := by
  have η0 := (abs_nonneg _).trans near
  have κ1 : κ ≤ 1 / 10 := by linarith [(abs_le.1 near).2]
  have v : |2 * u ^ 2 - 1| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith [abs_le.1 w]⟩
  have four : |κ ^ 4 - k ^ 4| ≤ η * (1 / 100) := by
    rw [show κ ^ 4 - k ^ 4 = (κ - k) * ((κ + k) * (κ ^ 2 + k ^ 2)) by ring, abs_mul]
    refine mul_le_mul near ((abs_of_nonneg (by positivity)).trans_le ?_) (abs_nonneg _) η0
    exact (mul_le_mul (show κ + k ≤ 1 / 5 by linarith) (show κ ^ 2 + k ^ 2 ≤ 1 / 50 by nlinarith) (by positivity) (by norm_num)).trans (by norm_num)
  have x1 := abs_le.1 ((abs_mul ..).trans_le (mul_le_mul near w (abs_nonneg _) η0))
  have x2 := abs_le.1 ((abs_mul ..).trans_le (mul_le_mul four v (abs_nonneg _) (by positivity)))
  rw [abs_le]; constructor <;> linarith [x1.1, x1.2, x2.1, x2.2]
theorem small_terms {κ u δ : ℝ} (κ0 : 0 < κ) (κ1 : κ ≤ 1 / 10) (w : |u| ≤ 1) (d : δ ≤ 2 * (κ ^ 25 * (1 - κ ^ 25)⁻¹)) :
    κ ^ 9 * (1 - κ)⁻¹ ≤ κ ^ 9 * 1.12 ∧ δ ≤ κ ^ 9 / 100 ∧ κ ^ 9 ≤ 1 / 10 ^ 9 ∧
    0.7 ≤ 1 + 2 * κ * u + 2 * κ ^ 4 * (2 * u ^ 2 - 1) ∧ 1 + 2 * κ * u + 2 * κ ^ 4 * (2 * u ^ 2 - 1) ≤ 1.3 := by
  have i1 : (1 - κ)⁻¹ ≤ 1.12 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have m (n : ℕ) : κ ^ n ≤ (1 / 10) ^ n := pow_le_pow_left₀ κ0.le κ1 n
  have q : (1 - κ ^ 25)⁻¹ ≤ 2 := by have := m 25; rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have q' := mul_le_mul_of_nonneg_left q (pow_pos κ0 25).le
  have r := mul_le_mul_of_nonneg_left (m 16) (pow_pos κ0 9).le
  rw [← pow_add] at r
  have v : |2 * u ^ 2 - 1| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith [abs_le.1 w]⟩
  have x1 := abs_le.1 ((abs_mul ..).trans_le (mul_le_mul ((abs_of_pos κ0).trans_le κ1) w (abs_nonneg _) (by norm_num)))
  have x2 := abs_le.1 ((abs_mul ..).trans_le (mul_le_mul ((abs_of_pos (pow_pos κ0 4)).trans_le (m 4)) v (abs_nonneg _) (by norm_num)))
  refine ⟨mul_le_mul_of_nonneg_left i1 (pow_pos κ0 9).le, by linarith [pow_pos κ0 9], (m 9).trans (by norm_num), ?_, ?_⟩ <;> linarith [x1.1, x1.2, x2.1, x2.2]
/-- Five times the mass of a class, up to `err`. -/
theorem class_near {a k : ℚ} (h : Close a k) (c : ℝ) (r : Fin 5) : ∃ t : ℝ, 5 * classMass 5 (gauss a c) r.val = .ofReal t ∧
    |t - (1 + 2 * (k : ℝ) * cos (angle (2 * π * c / 5) r) + 2 * (k : ℝ) ^ 4 * (2 * cos (angle (2 * π * c / 5) r) ^ 2 - 1))| ≤ (err k : ℝ) := by
  have near := h.near
  obtain ⟨a0, -, -, k0, k1, -⟩ := h
  have a0 : (0 : ℝ) < a := by exact_mod_cast a0
  have k0 : (0 : ℝ) ≤ k := Rat.cast_nonneg.2 (le_trans (by norm_num [eta]) k0)
  have k1 : (k : ℝ) + eta ≤ 1 / 10 := by have := (Rat.cast_le (K := ℝ)).2 k1; push_cast at this; exact this
  refine ⟨5 * (theta (a / 5) ((c - r.val) / 5) / theta a c), ?_, ?_⟩
  · rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    exact congrArg _ (by simpa [classMass] using tsum_gauss_class a0.ne' c (m := 5) (by norm_num) r.val)
  have p := abs_le.1 (theta_cos (s := a / 5) (by positivity) ((c - r.val) / 5))
  have b := theta_mem a0 le_rfl c
  have d := delta_le_geom a0
  rw [show -2 * π ^ 2 * (a : ℝ) ^ 2 = (25 : ℕ) * (-2 * π ^ 2 * (a / 5) ^ 2) by push_cast; ring, exp_nat_mul] at d
  rw [show 2 * π * ((c - r.val) / 5) = angle (2 * π * c / 5) r by unfold angle; ring, cos_two_mul,
    show (a : ℝ) / 5 * √(2 * π) = a * √(2 * π) / 5 by ring] at p
  have κ0 := exp_pos (-2 * π ^ 2 * (a / 5 : ℝ) ^ 2)
  have w := abs_cos_le_one (angle (2 * π * c / 5) r)
  have s0 : 0 < a * √(2 * π) := by positivity
  generalize exp _ = κ at *
  generalize cos _ = u at *
  generalize a * √(2 * π) = s at *
  have κ1 : κ ≤ k + eta := by linarith [(abs_le.1 near).2]
  obtain ⟨q, δ, m9, y0, y1⟩ := small_terms κ0 (κ1.trans k1) w d
  have gap := abs_le.1 (terms_near κ0 near k0 k1 w)
  have n9 := pow_le_pow_left₀ κ0.le κ1 9
  have q := mul_le_mul_of_nonneg_left q s0.le
  have δ := mul_le_mul_of_nonneg_left δ s0.le
  have fin := abs_le.1 (quotient_near (N := theta (a / 5) ((c - r.val) / 5)) (D := theta a c) y0 y1 (pow_pos κ0 9) m9 s0 (by linarith [p.1])
    (by linarith [p.2]) (by linarith [b.1]) (by linarith [b.2]))
  simp only [err]; push_cast
  rw [abs_le]; constructor <;> linarith [fin.1, fin.2, gap.1, gap.2]
/-- The size of `x`. -/
theorem size_le {k : ℚ} (k0 : 0 ≤ k) {e u : ℝ} (he : |e| ≤ err k) (hu : |u| ≤ 1) :
    |e - 2 * (k : ℝ) ^ 4 + 2 * k * u + 4 * (k : ℝ) ^ 4 * u ^ 2| ≤ (reach k : ℝ) := by
  have k0 : (0 : ℝ) ≤ k := by exact_mod_cast k0
  have := abs_le.1 he; have := abs_le.1 hu
  have u2 : u ^ 2 ≤ 1 := by nlinarith
  simp only [reach]; push_cast
  rw [abs_le]; constructor <;> nlinarith [pow_nonneg k0 4, sq_nonneg u]
theorem Close.small {a k : ℚ} (h : Close a k) : 0 ≤ k ∧ 0 ≤ err k ∧ reach k ≤ 1 / 2 := by
  obtain ⟨-, -, -, k0, k1, -⟩ := h
  have η : 0 < eta ∧ eta ≤ 1 / 100 := by norm_num [eta]
  have k2 : 0 ≤ k := η.1.le.trans k0
  have := pow_le_pow_left₀ (by linarith) k1 9; have := pow_le_pow_left₀ k2 (show k ≤ 1 / 10 by linarith) 4
  exact ⟨k2, by unfold err; have := η.1; positivity, by unfold reach err; norm_num at *; linarith⟩
theorem moment_eq {a c α : ℝ} {t : Fin 5 → ℝ} (e : ∀ r : Fin 5, 5 * classMass 5 (gauss a c) r.val = .ofReal (t r)) (t0 : ∀ r, 0 < t r) :
    moment a c α = .ofReal ((∑ r, t r ^ α) / 5) := by
  simp only [moment, e, ENNReal.ofReal_rpow_of_pos (t0 _)]
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_sum_of_nonneg fun _ _ => (rpow_pos_of_pos (t0 _) _).le, ENNReal.ofReal_ofNat]
theorem Up.sound {a α k ℓ : ℚ} (h : Up a α k ℓ) (c : ℝ) : moment a c α ≤ .ofReal (exp ℓ) := by
  obtain ⟨cl, α0, αX, l0, go⟩ := h
  obtain ⟨k0, e0, X⟩ := cl.small
  choose t e near using class_near cl c
  have e0 : (0 : ℝ) ≤ err k := by exact_mod_cast e0
  have X : (reach k : ℝ) ≤ 1 / 2 := by have := (Rat.cast_le (K := ℝ)).2 X; push_cast at this; exact this
  have lo (r) := size_le k0 ((abs_neg _).trans_le (abs_of_nonneg e0).le) (abs_cos_le_one (angle (2 * π * c / 5) r))
  have hi (r) := size_le k0 (abs_of_nonneg e0).le (abs_cos_le_one (angle (2 * π * c / 5) r))
  have t0 (r) : 0 < t r := by linarith [(abs_le.1 (near r)).1, (abs_le.1 (lo r)).1]
  rw [moment_eq e t0]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (expLo_le l0))
  have s := sum_le_weigh (2 * π * c / 5) (series α (err k - 2 * k ^ 4) (2 * k) (4 * k ^ 4) 0 14) 0
  have one (r) : t r ^ (α : ℝ) ≤ cos (angle (2 * π * c / 5) r) ^ 0 * ev (cos (angle (2 * π * c / 5) r))
      (series α (err k - 2 * k ^ 4) (2 * k) (4 * k ^ 4) 0 14) + rest α k := by
    have n := (abs_le.1 (series_near (hi r) X α0 (by exact_mod_cast αX))).2
    refine (rpow_le_rpow (t0 r).le (show _ ≤ 1 + _ by linarith [(abs_le.1 (near r)).2]) (by exact_mod_cast α0)).trans (sub_le_iff_le_add'.1 n) |>.trans_eq ?_
    simp only [ev_series, rest, pow_zero, one_mul, zero_add]; push_cast; rfl
  have := sum_le_sum fun r (_ : r ∈ univ) => one r
  have go := (Rat.cast_le (K := ℝ)).2 go
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Rat.cast_add, Nat.cast_ofNat] at this go
  linarith
theorem Down.sound {a α k ℓ : ℚ} (h : Down a α k ℓ) : .ofReal (exp ℓ) ≤ moment a 0 α := by
  obtain ⟨cl, α0, αX, l0, l1, go⟩ := h
  obtain ⟨k0, e0, X⟩ := cl.small
  choose t e near using class_near cl 0
  rw [mul_zero, zero_div] at near
  have e0 : (0 : ℝ) ≤ err k := by exact_mod_cast e0
  have X : (reach k : ℝ) ≤ 1 / 2 := by have := (Rat.cast_le (K := ℝ)).2 X; push_cast at this; exact this
  have lo (r) := size_le k0 ((abs_neg _).trans_le (abs_of_nonneg e0).le) (abs_cos_le_one (angle 0 r))
  have t0 (r) : 0 < t r := by linarith [(abs_le.1 (near r)).1, (abs_le.1 (lo r)).1]
  rw [moment_eq e t0]
  refine ENNReal.ofReal_le_ofReal ((le_expHi l0 l1).trans ?_)
  have s := sum_eq_weigh (series α (-err k - 2 * k ^ 4) (2 * k) (4 * k ^ 4) 0 14) 0
  have one (r) : cos (angle 0 r) ^ 0 * ev (cos (angle 0 r)) (series α (-err k - 2 * k ^ 4) (2 * k) (4 * k ^ 4) 0 14) ≤ t r ^ (α : ℝ) + rest α k := by
    have n := (abs_le.1 (series_near (lo r) X α0 (by exact_mod_cast αX))).1
    have m := rpow_le_rpow (by linarith [(abs_le.1 (lo r)).1]) (show 1 + (-err k - 2 * k ^ 4 + 2 * k * cos (angle 0 r) + 4 * k ^ 4 * cos (angle 0 r) ^ 2) ≤ t r by
      linarith [(abs_le.1 (near r)).1]) (show (0 : ℝ) ≤ α by exact_mod_cast α0)
    simp only [ev_series, rest, pow_zero, one_mul, zero_add]; push_cast; linarith
  have := sum_le_sum fun r (_ : r ∈ univ) => one r
  have go := (Rat.cast_le (K := ℝ)).2 go
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Rat.cast_sub, Nat.cast_ofNat] at this go
  linarith
end Ml87.Pingo.Lift.Size
