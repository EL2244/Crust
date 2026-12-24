import Common.Ladder.Statement.Classes
import Common.Ladder.Proof.HintDirect
import Common.Ladder.Proof.Counts
/-! # The class sums of a Gaussian -/
noncomputable section
namespace Common.Ladder
open Classical Finset Real Common.Gauss
open scoped ENNReal

/-- Poisson summation with the first harmonic kept. -/
theorem theta_le_harmonic {s : ℝ} (hs : 0 < s) (u : ℝ) : theta s u ≤ s * √(2 * π) *
    (1 + 2 * exp (-2 * π ^ 2 * s ^ 2) * cos (2 * π * u) + (delta s - 2 * exp (-2 * π ^ 2 * s ^ 2))) := by
  set F : ℤ → ℂ := fun n => Complex.exp (-π * ((2 * π * s ^ 2 : ℝ) : ℂ) * n ^ 2 + 2 * π * (Complex.I * u) * n)
  have e : ∀ n : ℤ, F n = Complex.exp (((-2 * π ^ 2 * s ^ 2 * (n : ℝ) ^ 2 : ℝ) : ℂ) + ((2 * π * u * n : ℝ) : ℂ) * Complex.I) :=
    fun n => congrArg Complex.exp (by push_cast; ring)
  have hn : ∀ n : ℤ, ‖F n‖ = exp (-2 * π ^ 2 * s ^ 2 * (n : ℝ) ^ 2) := fun n => by
    rw [e, Complex.exp_add, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal, mul_one]
  have hr : ∀ n : ℤ, (F n).re = exp (-2 * π ^ 2 * s ^ 2 * (n : ℝ) ^ 2) * cos (2 * π * u * n) := fun n => by
    rw [e, Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hg := summable_delta hs
  have h1 : ∀ n : ℕ, ‖F ((n : ℤ) + 1)‖ = exp (-2 * π ^ 2 * s ^ 2 * ((n : ℝ) + 1) ^ 2) := fun n => by
    rw [hn]; push_cast; ring_nf
  have h2 : ∀ n : ℕ, ‖F (-((n : ℤ) + 1))‖ = exp (-2 * π ^ 2 * s ^ 2 * ((n : ℝ) + 1) ^ 2) := fun n => by
    rw [hn]; push_cast; ring_nf
  have s1 : Summable fun n : ℕ => F ((n : ℤ) + 1) := .of_norm (by simpa only [h1] using hg)
  have s2 : Summable fun n : ℕ => F (-((n : ℤ) + 1)) := .of_norm (by simpa only [h2] using hg)
  have hg' := ((summable_nat_add_iff 1).2 hg).hasSum
  have b1 := (Complex.re_le_norm _).trans (tsum_of_norm_bounded hg' fun n => (h1 (n + 1)).le)
  have b2 := (Complex.re_le_norm _).trans (tsum_of_norm_bounded hg' fun n => (h2 (n + 1)).le)
  have p := congrArg Complex.re (theta_poisson hs u)
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at p
  rw [p]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [show (∑' n : ℤ, Complex.exp (-π * ((2 * π * s ^ 2 : ℝ) : ℂ) * n ^ 2 + 2 * π * (Complex.I * u) * n)) = ∑' n, F n from rfl,
    tsum_of_add_one_of_neg_add_one s1 s2, s1.tsum_eq_zero_add, s2.tsum_eq_zero_add, delta, hg.tsum_eq_zero_add]
  simp only [Complex.add_re, hr, Nat.cast_zero, zero_add, Int.cast_neg, Int.cast_one, Int.cast_zero, neg_sq, one_pow, mul_one,
    mul_neg, cos_neg, mul_zero, cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, exp_zero]
  linarith
theorem class_le {a : ℝ} (ha : 2 ≤ a) (u : ℝ) (x : ℤ) : 9 * classMass 9 (gauss a u) x ≤
    .ofReal (exp (2 * ripple a * cos (2 * π * ((u - x) / 9)) + 4 * ripple a ^ 4)) := by
  have a0 : 0 < a := by linarith
  have m : classMass 9 (gauss a u) x = .ofReal (theta (a / 9) ((u - x) / 9) / theta a u) := by
    simpa [classMass] using tsum_gauss_class a0.ne' u (m := 9) (by norm_num) x
  rw [m, ← ENNReal.ofReal_ofNat 9, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have t1 := theta_le_harmonic (s := a / 9) (by linarith) ((u - x) / 9)
  have t2 := (theta_mem a0 le_rfl u).1
  have r1 := ratio_small ha
  have d1 := delta_le_two (s := a / 9) (by linarith)
  have d2 := delta_le_geom a0
  have e : exp (-2 * π ^ 2 * a ^ 2) = exp (-2 * π ^ 2 * a ^ 2 / 81) ^ 81 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [show -2 * π ^ 2 * (a / 9) ^ 2 = -2 * π ^ 2 * a ^ 2 / 81 by ring] at d1 t1
  rw [e] at d2
  unfold ripple
  have r0 := exp_pos (-2 * π ^ 2 * a ^ 2 / 81)
  generalize exp (-2 * π ^ 2 * a ^ 2 / 81) = r at *
  have r4 : 0 < r ^ 4 := by positivity
  have r41 : r ^ 4 ≤ 0.021 := (pow_le_pow_left₀ r0.le r1 4).trans (by norm_num)
  have r81 : r ^ 81 ≤ r ^ 4 * 0.01 := by
    rw [show 81 = 4 + 77 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ r0.le r1 77).trans (by norm_num)) r4.le
  have i1 : (1 - r)⁻¹ ≤ 1.62 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
  have i2 : (1 - r ^ 81)⁻¹ ≤ 1.5 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
  have d1' : delta (a / 9) ≤ 2 * r + 3.24 * r ^ 4 := by nlinarith
  have d2' : delta a ≤ 0.03 * r ^ 4 := by
    have := mul_le_mul r81 i2 (inv_nonneg.2 (by linarith)) (by positivity)
    linarith
  have c0 : 0 < a * √(2 * π) := by positivity
  generalize 2 * r * cos (2 * π * ((u - x) / 9)) = y at *
  have x1 := add_one_le_exp (y + 3.24 * r ^ 4)
  have x2 := add_one_le_exp (0.76 * r ^ 4)
  have x0 := exp_pos (y + 3.24 * r ^ 4)
  have x3 : 1 ≤ exp (0.76 * r ^ 4) * (1 - delta a) := by nlinarith
  rw [← mul_div_assoc, div_le_iff₀ (theta_pos a0 u), show y + 4 * r ^ 4 = (y + 3.24 * r ^ 4) + 0.76 * r ^ 4 by ring, exp_add]
  calc _ ≤ a * √(2 * π) * (1 + y + (delta (a / 9) - 2 * r)) := by linarith
    _ ≤ a * √(2 * π) * (exp (y + 3.24 * r ^ 4) * (exp (0.76 * r ^ 4) * (1 - delta a))) :=
      mul_le_mul_of_nonneg_left (by nlinarith) c0.le
    _ = exp (y + 3.24 * r ^ 4) * exp (0.76 * r ^ 4) * (a * √(2 * π) * (1 - delta a)) := by ring
    _ ≤ _ := by gcongr
/-- The first three harmonics vanish over nine evenly spaced angles. -/
theorem sum_cos (m : ℕ) (m0 : 0 < m) (m9 : m < 9) (u : ℝ) : ∑ k ∈ range 9, cos (m * (2 * π * ((u - k) / 9))) = 0 := by
  have p := pi_pos
  have a : (0 : ℝ) < m := by exact_mod_cast m0
  have b : (m : ℝ) < 9 := by exact_mod_cast m9
  have s : 0 < sin (m * π / 9) := sin_pos_of_pos_of_lt_pi (by positivity) (by rw [div_lt_iff₀ (by norm_num)]; nlinarith)
  let f : ℕ → ℝ := fun k => sin (m * (2 * π * ((u - k) / 9)) + m * π / 9)
  have t : ∀ k : ℕ, 2 * sin (m * π / 9) * cos (m * (2 * π * ((u - k) / 9))) = f k - f (k + 1) := fun k => by
    simp only [f]
    rw [show (m : ℝ) * (2 * π * ((u - (k + 1 : ℕ)) / 9)) + m * π / 9 = m * (2 * π * ((u - k) / 9)) - m * π / 9 by push_cast; ring,
      sin_add, sin_sub]
    ring
  have z : f 9 = f 0 := by
    simp only [f]
    rw [← sin_add_nat_mul_two_pi _ m]; congr 1; push_cast; ring
  have := sum_range_sub' f 9
  rw [z, sub_self, ← sum_congr rfl fun k _ => t k, ← mul_sum] at this
  exact (mul_eq_zero.1 this).resolve_left (by positivity)
theorem mean_exp_cos {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (u : ℝ) :
    ∑ k ∈ range 9, exp (t * cos (2 * π * ((u - k) / 9))) ≤ 9 * exp (t ^ 2 / 4) := by
  have one : ∀ θ : ℝ, exp (t * cos θ) ≤ 1 + t ^ 2 / 4 + t ^ 4 * (5 / 192) + (t + t ^ 3 / 8) * cos ((1 : ℕ) * θ) +
      (t ^ 2 / 4 + t ^ 4 * (5 / 192)) * cos ((2 : ℕ) * θ) + t ^ 3 / 24 * cos ((3 : ℕ) * θ) := fun θ => by
    have c1 := abs_cos_le_one θ
    have h := (abs_le.1 (exp_bound (x := t * cos θ) (by rw [abs_mul, abs_of_nonneg t0]; nlinarith [abs_nonneg (cos θ)])
      (n := 4) (by norm_num))).2
    rw [show |t * cos θ| ^ 4 = (t * cos θ) ^ 4 from (Even.pow_abs (by decide) _)] at h
    simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h
    push_cast at h ⊢
    rw [one_mul, cos_two_mul, cos_three_mul]
    have c2 : cos θ ^ 2 ≤ 1 := cos_sq_le_one θ
    have c4 : t ^ 4 * cos θ ^ 4 ≤ t ^ 4 * cos θ ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (cos θ)]) (by positivity)
    norm_num at h
    nlinarith
  refine (sum_le_sum fun k _ => one _).trans ?_
  simp only [sum_add_distrib, ← mul_sum, sum_cos 1 (by norm_num) (by norm_num), sum_cos 2 (by norm_num) (by norm_num),
    sum_cos 3 (by norm_num) (by norm_num), sum_const, card_range, nsmul_eq_mul]
  have := quadratic_le_exp_of_nonneg (x := t ^ 2 / 4) (by positivity)
  have : 0 ≤ t ^ 4 := by positivity
  push_cast
  nlinarith
theorem ripple_pos (a : ℝ) : 0 < ripple a := exp_pos _
theorem sharpSum : SharpSum := fun a u α ha α0 h => by
  have r0 := ripple_pos a
  have k : ∀ r : Fin 9, (9 * classMass 9 (gauss a u) r.val) ^ α ≤
      .ofReal (exp (α * (4 * ripple a ^ 4)) * exp (2 * α * ripple a * cos (2 * π * ((u - r.val) / 9)))) := fun r => by
    refine (ENNReal.rpow_le_rpow (class_le ha u r.val) α0.le).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul, ← exp_add]
    congr 2; push_cast; ring
  refine ENNReal.div_le_of_le_mul ((sum_le_sum fun r _ => k r).trans ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← ENNReal.ofReal_ofNat 9, ← ENNReal.ofReal_mul (exp_pos _).le,
    ← mul_sum, Fin.sum_univ_eq_sum_range (fun k : ℕ => exp (2 * α * ripple a * cos (2 * π * ((u - k) / 9)))) 9]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (mean_exp_cos (by positivity) h u) (exp_pos _).le).trans_eq ?_)
  rw [mul_left_comm, ← exp_add, mul_comm]
  congr 2; ring
theorem renyi_classes {a₁ a₂ α : ℝ} {k₁ k₂ : ℝ≥0∞} (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0) (hα : 1 < α) (c₁ : ∀ u, classSum α a₁ u ≤ k₁)
    (c₂ : ∀ u, classSum α a₂ u ≤ k₂) (u : Vec 5 ℝ × Vec 6 ℝ) :
    renyi α (gaussAt a₁ a₂ u) (conv Stock.key (restAt a₁ a₂ u)) ≤ k₁ ^ 1280 * k₂ ^ 1536 := by
  have one : ∀ a u : ℝ, a ≠ 0 → renyi α (gauss a u) (conv nine (rest a u)) = classSum α a u := fun a u h =>
    (deconvolution.1 4 _ ((deconvolution.2 a u h).2 _) (.inl (deconvolution.2 a u h).1)).2.2.2 α hα
  rw [conv_restAt]
  exact renyi_indep₂ hα (fun i => (one _ _ h₁).trans_le (c₁ _)) fun i => (one _ _ h₂).trans_le (c₂ _)
theorem hintClasses : HintClasses := fun W H x α k₁ k₂ D hF h0 h1 hα o₁ o₂ c₁ c₂ => by
  have w := H.wide_le hF.1 h0 h1
  have a1 : H.a₁ ≠ 0 := (lt_of_lt_of_le (by norm_num) hF.2.1.2.2.1).ne'
  have a2 : H.a₂ ≠ 0 := (lt_of_lt_of_le (by norm_num) hF.2.2.2.2.1).ne'
  have he : W.mlwe65 (H.toStock D) = onReal W Stock.key (H.toStock D) - onUniform W (H.toStock D) := rfl
  rw [H.onReal_eq, H.onUniform_eq] at he
  rw [H.real_eq D hF, H.ideal_eq, he]
  have cr := (H.cut D fun a h => (H.post h).map (image a.2)).2
  have ci := (H.cut D fun _ _ => unif _).1
  let mid (h : Fin H.N → Hint) := (H.centres h).bind (gaussAt H.a₁ H.a₂)
  have S := fun K K' : (Fin H.N → Hint) → PMF Pair => swap _ _ _ _ W.env W.matrix
    (fun a => H.shows H.Narrow fun y => (K y).map (image a.2)) (fun a => H.shows H.Narrow fun y => (K' y).map (image a.2))
    fun a x => x.elim (pure False) (D a)
  have k1 : 1 ≤ k₁ ^ 1280 * k₂ ^ 1536 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ o₁) (one_le_pow₀ o₂)
  have r1 := (S H.post mid).2.1 _ (exp_pos _).le fun a => Hinting.shows_ratio
    (ENNReal.one_le_ofReal.2 (one_le_exp (by positivity))) (fun y hy => H.post_le hF hy) _
  have r3 := (S mid H.sim).2.2 α _ hα (zero_le_one.trans k1) fun a => Hinting.shows_renyi hα (ENNReal.one_le_ofReal.2 k1)
    (fun y => renyi_bind_right hα _ fun u _ => (renyi_classes a1 a2 hα c₁ c₂ u).trans_eq (by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_pow (by linarith)])) _
  have n0 : 0 ≤ H.run D H.Narrow fun a h => (H.sim h).map (image a.2) := pr_nonneg _ _
  rw [mul_assoc]
  refine cr.trans ((add_comm _ _).trans_le (add_le_add w (r1.trans (mul_le_mul_of_nonneg_left (r3.trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow n0 (sub_le_iff_le_add.1 ?_) (sub_nonneg.2 ?_)) (by positivity))) (exp_pos _).le))))
  · exact sub_le_sub_left ci _
  · rw [one_div]; exact inv_le_one_of_one_le₀ hα.le
theorem hintMasses : HintMasses := by
  refine ⟨fun W H x k₁ k₂ D hF h0 h1 o₁ o₂ c₁ c₂ => ?_, fun a u ha y => ?_⟩
  · have w := H.wide_le hF.1 h0 h1
    have one : ∀ {a k : ℝ}, 3 ≤ a → (∀ u y, 9 * classMass 9 (gauss a u) y ≤ .ofReal k) → ∀ u,
        RatioLe (.ofReal k) (gauss a u) (conv nine (rest a u)) := fun {a k} h c u y =>
      have a0 : a ≠ 0 := (lt_of_lt_of_le (by norm_num) h).ne'
      ((deconvolution.1 4 _ ((deconvolution.2 a u a0).2 _) (.inl (deconvolution.2 a u a0).1)).1 y).trans_le
        (mul_le_mul_left (c u y) _)
    have he : W.mlwe65 (H.toStock D) = onReal W Stock.key (H.toStock D) - onUniform W (H.toStock D) := rfl
    rw [H.onReal_eq, H.onUniform_eq] at he
    rw [H.real_eq D hF, H.ideal_eq, he]
    have cr := (H.cut D fun a h => (H.post h).map (image a.2)).2
    have ci := (H.cut D fun _ _ => unif _).1
    let mid (h : Fin H.N → Hint) := (H.centres h).bind (gaussAt H.a₁ H.a₂)
    have S := fun K K' : (Fin H.N → Hint) → PMF Pair => swap _ _ _ _ W.env W.matrix
      (fun a => H.shows H.Narrow fun y => (K y).map (image a.2)) (fun a => H.shows H.Narrow fun y => (K' y).map (image a.2))
      fun a x => x.elim (pure False) (D a)
    have k1 : 1 ≤ k₁ ^ 1280 * k₂ ^ 1536 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ o₁) (one_le_pow₀ o₂)
    have r1 := (S H.post mid).2.1 _ (exp_pos _).le fun a => Hinting.shows_ratio
      (ENNReal.one_le_ofReal.2 (one_le_exp (by positivity))) (fun y hy => H.post_le hF hy) _
    have r2 := (S mid H.sim).2.1 _ (zero_le_one.trans k1) fun a => Hinting.shows_ratio (ENNReal.one_le_ofReal.2 k1)
      (fun y _ => .bind_right _ fun u _ => by
        rw [conv_restAt, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_pow (by linarith)]
        exact ratioLe_indep₂ (fun i => one hF.2.1.2.2.1 c₁ _) fun i => one hF.2.2.2.2.1 c₂ _) _
    rw [mul_assoc]
    refine cr.trans ((add_comm _ _).trans_le (add_le_add w (r1.trans (mul_le_mul_of_nonneg_left (r2.trans
      (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.1 ?_) (by positivity))) (exp_pos _).le))))
    exact sub_le_sub_left ci _
  · rw [← ENNReal.ofReal_toReal (classMass_ne_top 9 (gauss a u) y), ← ENNReal.ofReal_ofNat 9, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (class_gauss ha u y)).2])
theorem sharp_eq {α : ℝ} (hα : 1 < α) (a₁ a₂ : ℝ) : (exp (α * (α * ripple a₁ ^ 2 + 4 * ripple a₁ ^ 4)) ^ 1280 *
    exp (α * (α * ripple a₂ ^ 2 + 4 * ripple a₂ ^ 4)) ^ 1536) ^ (1 / α) = sharp α a₁ a₂ := by
  have : α ≠ 0 := (zero_lt_one.trans hα).ne'
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_mul, sharp]
  congr 1; push_cast; field_simp
theorem sharpRenyi : SharpRenyi := fun W α hα => by
  have α0 : 0 < α := by linarith
  refine ⟨fun a₁ a₂ u h₁ h₂ t₁ t₂ => ?_, fun H x D hF h0 h1 t₁ t₂ => ?_⟩
  · have sp : ∀ a v : ℝ, 2 ≤ a → Splits (gauss a v) := fun a v h =>
      have := deconvolution.2 a v (two_pos.trans_le h).ne'; ⟨this.1, this.2 9⟩
    have wide : ∀ D, onReal W (gaussAt a₁ a₂ u) D ≤
        sharp α a₁ a₂ * (W.mlwe65 (widenM (restAt a₁ a₂ u) D) + onUniform W D) ^ (1 - 1 / α) := fun D => by
      have := (anyWidth W (fun i => gauss a₁ (u.1 i)) (fun i => gauss a₂ (u.2 i)) D _ _ (fun i => ⟨sp _ _ h₁, (exp_pos _).le⟩)
        fun i => ⟨sp _ _ h₂, (exp_pos _).le⟩).2 α hα (fun i => sharpSum a₁ (u.1 i) α h₁ α0 t₁) fun i => sharpSum a₂ (u.2 i) α h₂ α0 t₂
      rwa [prod_const, prod_const, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin, sharp_eq hα] at this
    refine ⟨wide, fun full ω B hW => ?_⟩
    have e : W.nma full (gaussAt a₁ a₂ u) ω B = onReal W (gaussAt a₁ a₂ u) (toMlwe W full ω B) := nma_eq ..
    have l : onUniform W (toMlwe W full ω B) ≤ W.stmsis65 (toStmsis W full B) := uniform_le hW full ω B
    have p : 0 ≤ W.mlwe65 (widenM (restAt a₁ a₂ u) (toMlwe W full ω B)) + onUniform W (toMlwe W full ω B) := by
      rw [World.mlwe65, ← mlwe_conv]
      exact (sub_add_cancel _ _).ge.trans' (pr_nonneg _ _)
    have : 0 ≤ 1 - 1 / α := by rw [sub_nonneg, div_le_one α0]; exact hα.le
    have : 0 ≤ sharp α a₁ a₂ := (exp_pos _).le
    refine e ▸ (wide _).trans ?_
    gcongr
  · have one : ∀ a, 1 ≤ exp (α * (α * ripple a ^ 2 + 4 * ripple a ^ 4)) := fun a => one_le_exp (by positivity)
    have := hintClasses W H x α _ _ D hF h0 h1 hα (one _) (one _)
      (fun u => sharpSum _ u α (by linarith [hF.2.1.2.2.1]) α0 t₁) fun u => sharpSum _ u α (by linarith [hF.2.2.2.2.1]) α0 t₂
    rwa [sharp_eq hα] at this

/-! ## Numbers -/
theorem ripple_le {a y b : ℝ} (y0 : 0 ≤ y) (h : 16 * y ≤ 2 * 9.8696 * a ^ 2 / 81) (b0 : 0 < b)
    (hb : 1 ≤ b * (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120) ^ 16) : ripple a ≤ b := by
  have p := pi_sq_gt
  have l := sum_le_exp_of_nonneg y0 6
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at l
  have e : (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120) ^ 16 ≤ exp (16 * y) := by
    rw [show (16 : ℝ) = (16 : ℕ) by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num at l ⊢; linarith) _
  calc ripple a ≤ exp (-(16 * y)) := exp_le_exp.2 (by nlinarith [sq_nonneg a])
    _ ≤ b := by rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]; exact hb.trans (by gcongr)
theorem le_ripple {a w y b : ℝ} (a0 : 0 ≤ a) (aw : a ≤ w) (y0 : 0 ≤ y) (y1 : y ≤ 1) (h : 2 * 9.86961 * w ^ 2 / 81 ≤ 16 * y) (b0 : 0 ≤ b)
    (hb : b * (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 100) ^ 16 ≤ 1) : b ≤ ripple a := by
  have p : π ^ 2 ≤ 9.86961 := by nlinarith [pi_lt_d6, pi_pos]
  have l := exp_bound' y0 y1 (n := 5) (by norm_num)
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at l
  have e : exp (16 * y) ≤ (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 100) ^ 16 := by
    rw [show (16 : ℝ) = (16 : ℕ) by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by norm_num at l ⊢; linarith) _
  have a2 : a ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ a0 aw 2
  have : π ^ 2 * a ^ 2 ≤ 9.86961 * w ^ 2 := by gcongr
  calc b ≤ exp (-(16 * y)) := by
        rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
        exact (mul_le_mul_of_nonneg_left e b0).trans hb
    _ ≤ ripple a := exp_le_exp.2 (by linarith)
theorem level (n : ℕ) : (1 / 2 ^ n : ℝ) = exp (-(n * log 2)) := by rw [exp_neg, exp_nat_mul, exp_log two_pos, one_div]
theorem row {a α b ρ : ℝ} (h : ripple a ≤ ρ) (α0 : 0 < α) (b0 : 0 ≤ b) (t : 2 * α * ρ ≤ 1)
    (n : 2816 * (α * ρ ^ 2 + 4 * ρ ^ 4) + 192 * 0.6931471808 * (1 / α) ≤ b * 0.6931471803) :
    2 * α * ripple a ≤ 1 ∧ sharp α a a * (1 / 2 ^ 192) ^ (1 - 1 / α) ≤ 2 ^ (b - 192) := by
  have r0 := ripple_pos a
  refine ⟨le_trans (by gcongr) t, ?_⟩
  rw [level, ← exp_mul, sharp, ← exp_add, rpow_def_of_pos two_pos]
  have : α * ripple a ^ 2 + 4 * ripple a ^ 4 ≤ α * ρ ^ 2 + 4 * ρ ^ 4 := by gcongr
  have : log 2 * (1 / α) ≤ 0.6931471808 * (1 / α) := by gcongr; exact log_two_lt_d9.le
  have : b * 0.6931471803 ≤ b * log 2 := by gcongr; exact log_two_gt_d9.le
  exact exp_le_exp.2 (by push_cast; linarith)
theorem sharpSizes : SharpSizes := by
  simp only [SharpSizes, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨row (ρ := 0.0506) (ripple_le (y := 0.1865) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    row (ρ := 0.0203) (ripple_le (y := 0.24365) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    row (ρ := 0.002263) (ripple_le (y := 0.38076) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    row (ρ := 0.00064) (ripple_le (y := 0.46) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    row (ρ := 0.000157) (ripple_le (y := 0.548) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    row (ρ := 0.000007) (ripple_le (y := 0.746) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
theorem slack_up {a ρ : ℝ} (h : ripple a ≤ ρ) : slack a ≤ 2 * ρ + 4 * ρ ^ 4 := by
  have := ripple_pos a
  show 2 * ripple a + 4 * ripple a ^ 4 ≤ _
  gcongr
theorem massRow {a b ρ : ℝ} (h : ripple a ≤ ρ) (b0 : 0 ≤ b) (n : 2816 * (2 * ρ + 4 * ρ ^ 4) ≤ b * 0.6931471803) :
    (1 + slack a) ^ 1280 * (1 + slack a) ^ 1536 ≤ 2 ^ b := by
  have : b * 0.6931471803 ≤ b * log 2 := by gcongr; exact log_two_gt_d9.le
  rw [← pow_add, rpow_def_of_pos two_pos]
  refine (pow_le_pow_left₀ (by linarith [slack_pos a]) ((add_comm _ _).trans_le (add_one_le_exp _)) _).trans ?_
  rw [← exp_nat_mul]
  exact exp_le_exp.2 (by push_cast; linarith [slack_up h])
theorem massSizes : MassSizes := by
  simp only [MassSizes, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, massRow (ρ := 0.002263) (ripple_le (y := 0.38076) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num),
    massRow (ρ := 0.000635) (ripple_le (y := 0.4606) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num),
    massRow (ρ := 0.000157) (ripple_le (y := 0.548) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num),
    massRow (ρ := 0.000007) (ripple_le (y := 0.746) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)⟩
  have u := slack_up (ripple_le (a := 4) (y := 0.24369) (b := 0.02027) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have p := slack_pos 4
  have c : (1 + slack 4) ^ 16 ≤ 1.889 :=
    (pow_le_pow_left₀ (by linarith) (show _ ≤ (1.040541 : ℝ) by norm_num at u ⊢; linarith) _).trans (by norm_num)
  rw [← pow_add, show 1280 + 1536 = 16 * 176 from rfl, pow_mul, show (162 : ℝ) = (162 : ℕ) by norm_num, rpow_natCast]
  exact (pow_le_pow_left₀ (by positivity) c _).trans (by norm_num)
/-- An exponent `α A` against `L (1 - 1/α)` loses at least `c` at each order if `c² ≤ 4 A L`. -/
theorem lost {α A L c : ℝ} (α0 : 0 < α) (L0 : 0 < L) (h : c ^ 2 ≤ 4 * A * L) : c ≤ α * A + L * (1 / α) := by
  have e : α * (1 / α) = 1 := by field_simp
  have i0 : 0 < 1 / α := by positivity
  have A0 : 0 ≤ A := by nlinarith [sq_nonneg c]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have : α * A * (L * (1 / α)) = A * L := by rw [mul_comm α, mul_comm L, mul_assoc, ← mul_assoc α, e, one_mul]
  nlinarith [sq_nonneg (α * A - L * (1 / α))]
theorem lowWidths : LowWidths := by
  have sl : ∀ a, slack a = 2 * ripple a + 4 * ripple a ^ 4 := fun _ => rfl
  have low : ∀ {a ρ : ℝ}, ρ ≤ ripple a → 2 * ρ ≤ slack a := fun {a ρ} h => by
    have : 0 ≤ ripple a ^ 4 := by positivity
    rw [sl]; linarith
  have l1 := log_two_gt_d9
  have l2 := log_two_lt_d9
  have L0 : 0 < 192 * log 2 := by linarith
  refine ⟨fun a₁ a₂ p₁ p₂ => ⟨fun h₁ h₂ => ?_, fun h₁ h₂ => ?_, fun h₁ h₂ α hα => ?_, fun h₁ h₂ α hα => ?_⟩, ?_, ?_, ?_, fun α hα => ?_⟩
  · have f := fun {a} (p : 0 ≤ a) (h : a ≤ 5.7) => low (le_ripple (y := 0.495) (b := 0.00036) p h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))
    linarith [f p₁ h₁, f p₂ h₂]
  · have f := fun {a} (p : 0 ≤ a) (h : a ≤ 3.9) => low (le_ripple (y := 0.232) (b := 0.024) p h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))
    rw [level, ← exp_add]
    exact one_le_exp (by push_cast; linarith [f p₁ h₁, f p₂ h₂])
  · have f := fun {a} (p : 0 ≤ a) (h : a ≤ 3.24) => pow_le_pow_left₀ (by norm_num) (low (le_ripple (y := 0.16) (b := 0.0771) p h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) 2
    have := lost (α := α) (A := 640 * slack a₁ ^ 2 + 768 * slack a₂ ^ 2) (c := 192 * log 2) (by linarith) L0
      (by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith [f p₁ h₁, f p₂ h₂]) L0.le)
    rw [level, ← exp_mul, blunt, ← exp_add]
    exact one_le_exp (by push_cast; linarith)
  · have f := fun {a} (p : 0 ≤ a) (h : a ≤ 3) => pow_le_pow_left₀ (by norm_num) (le_ripple (y := 0.138) (b := 0.109) p h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) 2
    have := lost (α := α) (A := 1280 * ripple a₁ ^ 2 + 1536 * ripple a₂ ^ 2) (c := 192 * log 2) (by linarith) L0
      (by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith [f p₁ h₁, f p₂ h₂]) L0.le)
    have : 0 ≤ ripple a₁ ^ 4 ∧ 0 ≤ ripple a₂ ^ 4 := ⟨by positivity, by positivity⟩
    rw [level, ← exp_mul, sharp, ← exp_add]
    exact one_le_exp (by push_cast; linarith)
  · linarith [slack_up (ripple_le (a := 5.75) (y := 0.5035) (b := 0.000318) (by norm_num) (by norm_num) (by norm_num) (by norm_num))]
  · rw [level, level, ← exp_add]
    exact exp_le_exp.2 (by
      push_cast
      linarith [slack_up (ripple_le (a := 4) (y := 0.24369) (b := 0.02027) (by norm_num) (by norm_num) (by norm_num) (by norm_num))])
  · have f := pow_le_pow_left₀ (slack_pos _).le
      (slack_up (ripple_le (a := 3.3) (y := 0.1658) (b := 0.0705) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) 2
    rw [level, level, ← exp_mul, blunt, ← exp_add]
    exact exp_le_exp.2 (by norm_num at f ⊢; linarith)
  · have f := pow_le_pow_left₀ (by norm_num) (low (le_ripple (a := 4) (w := 4) (y := 0.244) (b := 0.0201) (by norm_num) le_rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) 2
    have := lost (α := α) (A := 640 * slack 4 ^ 2 + 768 * slack 4 ^ 2) (c := 50 * log 2) (by linarith) L0 (by nlinarith)
    rw [level, level, ← exp_mul, blunt, ← exp_add]
    exact exp_le_exp.2 (by push_cast; linarith)
end Common.Ladder
