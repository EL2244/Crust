import Ml87.Glaze.Joined.Proof.Figures.Fails
-- A copy of `Glaze.Joined.Proof.Figures.OneCheater` at the constants of ML-DSA-87.
/-! # One cheater, on the real scale -/
noncomputable section
namespace Glaze.Game.Joined.Qty
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical Function Glaze.Game.Qty
open Finset hiding image
open Pingo.Squares (err)
open scoped ENNReal NNReal RealInnerProductSpace

theorem Mono.meas (F : ℝ → ℝ) (hF : Mono F) : Measurable F := hF.1.measurable
theorem Mono.shift (F : ℝ → ℝ) (a : ℝ) (hF : Mono F) : Mono fun x => F (a + x) := ⟨fun _ _ h => hF.1 (by linarith), fun _ => hF.2 _⟩
theorem Mono.at {X : Type} [MeasurableSpace X] {F : ℝ → ℝ} (hF : Mono F) {f : X → ℝ} (hf : Measurable f) :
    Measurable fun x => ENNReal.ofReal (F (f x)) := (hF.meas.comp hf).ennreal_ofReal
theorem Mono.le {F : ℝ → ℝ} (hF : Mono F) {x y : ℝ} (hxy : x ≤ y) : ENNReal.ofReal (F x) ≤ .ofReal (F y) := ENNReal.ofReal_le_ofReal (hF.1 hxy)

/-! ## The exponential distribution -/
theorem lintegral_wait {f : ℝ → ℝ≥0∞} (hf : Measurable f) : ∫⁻ x, f x ∂wait = ∫⁻ x in Set.Ioi 0, .ofReal (exp (-x)) * f x :=
  lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf
theorem lintegral_exp_Ioi {c : ℝ} (hc : 0 < c) (y : ℝ) : ∫⁻ x in Set.Ioi y, .ofReal (exp (-c * x)) = .ofReal (exp (-c * y) / c) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (by linarith) y) (.of_forall fun _ => (exp_pos _).le), integral_exp_mul_Ioi (by linarith), neg_div_neg_eq]
theorem wait_mgf {t : ℝ} (ht : t < 1) : ∫⁻ x, .ofReal (exp (t * x)) ∂wait = .ofReal (1 / (1 - t)) := by
  rw [lintegral_wait (by fun_prop)]
  simp only [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  simpa [show ∀ x, -x + t * x = -(1 - t) * x from fun x => by ring] using lintegral_exp_Ioi (sub_pos.2 ht) 0
instance : IsProbabilityMeasure wait := ⟨by simpa using wait_mgf zero_lt_one⟩
theorem wait_pos : ∀ᵐ x ∂wait, 0 < x := (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
theorem wait_Ici (y : ℝ) : min 1 (.ofReal (exp (-y))) ≤ wait (Set.Ici y) := by
  rcases le_total y 0 with h | h
  · exact (min_le_left ..).trans ((measure_univ (μ := wait)).ge.trans (measure_mono_ae (wait_pos.mono fun x hx _ => h.trans hx.le)))
  · refine (min_le_right ..).trans (le_trans (le_of_eq ?_) (measure_mono Set.Ioi_subset_Ici_self))
    rw [wait, withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_left h]
    simpa using (lintegral_exp_Ioi one_pos y).symm

/-! ## The best score on a shell -/
def best (l h τ x : ℝ) : ℝ := sSup ((fun r => r * x - τ * r ^ 2 / 2) '' Set.Icc l h)
variable {l h τ : ℝ}
theorem le_best {r : ℝ} (hr : r ∈ Set.Icc l h) (x : ℝ) : r * x - τ * r ^ 2 / 2 ≤ best l h τ x :=
  le_csSup (isCompact_Icc.bddAbove_image (by fun_prop)) ⟨r, hr, rfl⟩
theorem best_le (hl : l ≤ h) {x y : ℝ} (H : ∀ r ∈ Set.Icc l h, r * x - τ * r ^ 2 / 2 ≤ y) : best l h τ x ≤ y :=
  csSup_le ((Set.nonempty_Icc.2 hl).image _) (by rintro _ ⟨r, hr, rfl⟩; exact H r hr)
theorem best_mono (e : Game.Qty.Ends l h) : Monotone (best l h τ) := fun x y hxy => best_le e.le fun r hr =>
  le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left hxy (e.low.trans hr.1)) _) (le_best hr y)
theorem best_add (e : Game.Qty.Ends l h) (x : ℝ) {y : ℝ} (hy : 0 ≤ y) : best l h τ (x + y) ≤ best l h τ x + 23.6 * y := best_le e.le fun r hr => by
  have := le_best (τ := τ) hr x
  have := mul_le_mul_of_nonneg_right (hr.2.trans (e.high.trans (show _ ≤ (23.6 : ℝ) by norm_num))) hy
  linarith

variable {F : ℝ → ℝ} {b b' c β : ℝ} {H : ℕ → ℝ → ℝ}
/-- The coins of the last rounding, by their tails. -/
theorem smeared {n N : ℕ} [NeZero N] (m : Fin n → Fin n → ℤ) {w : Fin n → Fin n → ℝ} (b0 : 0 < b) (hw : ∑ i, ∑ t, w i t ^ 2 ≤ (b / 2 ^ 13) ^ 2) (hF : Mono F) (e : Game.Qty.Ends l h) (A ξ : ℝ) :
    mean (Common.unif (Fin n → Fin n → Fin N)) (fun z => .ofReal (F (A + best l h τ (ξ + ∑ i, ∑ t, w i t * err N (m i t) (z i t))))) ≤
      ∫⁻ x, .ofReal (F (A + best l h τ ξ + smear b x)) ∂wait := by
  obtain ⟨M, hM⟩ := (Set.finite_range fun z : Fin n → Fin n → Fin N => ∑ i, ∑ t, w i t * err N (m i t) (z i t)).bddAbove
  have mono : Monotone fun y => F (A + best l h τ (ξ + y)) := fun x y hxy => hF.1 (add_le_add le_rfl (best_mono e (add_le_add le_rfl hxy)))
  refine (layers _ _ (wait.map fun x => b / 2 ^ 14 * (0.7071 * x + 0.7072)) 1 0 0 M (fun z _ => hM ⟨z, rfl⟩) (fun x => ?_) mono fun _ => hF.2 _).trans ?_
  · rw [one_mul, add_zero, sub_zero, Measure.map_apply (by fun_prop) measurableSet_Ici, ← mean_ind]
    refine le_trans (le_min (mean_ind_le_one ..) ?_) ((wait_Ici ((x / (b / 2 ^ 14) - 0.7072) / 0.7071)).trans (measure_mono fun y hy => ?_))
    · let s := 1 / (0.7071 * (b / 2 ^ 14))
      have s0 : 0 < s := by positivity
      refine (mean_mono _ (g' := fun z => .ofReal (exp (-(s * x))) * .ofReal (exp (∑ i, ∑ t, s * w i t * err N (m i t) (z i t)))) fun z _ => Honest.ind_le fun a => ?_).trans ?_
      · rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
        refine ENNReal.one_le_ofReal.2 (one_le_exp ?_)
        simp only [mul_assoc s, ← mul_sum]
        exact (neg_add_cancel (s * x)).ge.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left a s0.le))
      · rw [mean_mul]
        refine (mul_le_mul_right (Game.Qty.Gap.mean_coins _ _) _).trans ?_
        rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
        refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
        simp only [mul_pow, ← mul_sum]
        have := mul_le_mul_of_nonneg_left hw (sq_nonneg s)
        have e1 : s ^ 2 * (b / 2 ^ 13) ^ 2 = 4 / 0.7071 ^ 2 := by simp only [s]; field_simp; norm_num
        have e2 : s * x = x / (b / 2 ^ 14) / 0.7071 := by simp only [s]; field_simp
        rw [e2]; rw [e1] at this
        generalize x / (b / 2 ^ 14) = q at *
        norm_num at this ⊢; linarith
    · have hy := (div_le_iff₀ (by norm_num)).1 (Set.mem_Ici.1 hy)
      rw [Set.mem_preimage, Set.mem_Ici, ← div_le_iff₀' (by positivity)]
      linarith
  · rw [one_mul, zero_mul, add_zero, lintegral_map (f := fun u => .ofReal (F (A + best l h τ (ξ + (u + 0))))) ((mono.measurable.comp (measurable_add_const 0)).ennreal_ofReal) (by fun_prop)]
    refine lintegral_mono_ae (wait_pos.mono fun x hx => hF.le ?_)
    rw [add_zero, add_assoc, smear, mul_assoc]
    exact add_le_add le_rfl (best_add e ξ (by positivity))
/-- The word of the rotation, by the tails of the inner product. -/
theorem worded {R : Rotation} (hR : R.NearHaar) {k a : Vec 257} (hk : ‖k‖ = 1) (ha : ‖a‖ = 1) (hβ : 0 ≤ β) (hb : β ∈ Set.Icc b' b) (τ0 : c ≤ 0.16 ∧ c - 279 * τ ≤ 0.16) (hH : Majors b b' τ c H)
    (hF : Mono F) {s : ℕ} (hs : s < 63) (A y : ℝ) :
    mean R.law (fun ω => .ofReal (F (A + best (lo s) (hi s) τ (β * ⟪k, R.mean ω a⟫) + y))) ≤
      (1 + 2 ^ (-21.5 : ℝ)) * ∫⁻ u, .ofReal (F (A + 23.6 * (2.1 / 10 ^ 5) * b - c + b * H s u + y)) ∂projLaw 256 1 +
        2 ^ (-169.9 : ℝ) * .ofReal (F (A + 23.6 * (2.1 / 10 ^ 5) * b - c + (23.6 * (1 + 2⁻¹ ^ 16) * b + 0.16) + y)) := by
  have e := ends hs
  have b0 := hβ.trans hb.2
  refine (layers R.law (fun ω => ⟪k, R.mean ω a⟫) (projLaw 256 1) _ _ _ (1 + 2⁻¹ ^ 16) (fun ω hω => ?_) (hR.tails k a hk ha)
    (h := fun x => F (A + best (lo s) (hi s) τ (β * x) + y)) (fun x x' hx => hF.1 ?_) fun _ => hF.2 _).trans
    (add_le_add (mul_le_mul_right (lintegral_mono_ae ((projLaw_ae_bound 256 1 zero_le_one).mono fun u hu => hF.le ?_)) _) (mul_le_mul_right (hF.le ?_) _))
  · have := hR.norm ω hω a
    rw [ha, mul_one] at this
    exact (real_inner_le_norm _ _).trans (by rwa [hk, one_mul])
  · have := best_mono (τ := τ) e (mul_le_mul_of_nonneg_left hx hβ)
    linarith
  · have p := best_add (τ := τ) e (β * u) (show 0 ≤ β * (2.1 / 10 ^ 5) by positivity)
    have q : best (lo s) (hi s) τ (β * u) ≤ b * H s u - c := best_le e.le fun r hr => le_sub_iff_add_le.2 (hH.le s hs r hr β hb u (abs_le.1 hu))
    rw [mul_add]
    linarith [hb.2]
  · have : best (lo s) (hi s) τ (β * (1 + 2⁻¹ ^ 16)) ≤ 23.6 * (1 + 2⁻¹ ^ 16) * b + (0.16 - c) := best_le e.le fun r hr => by
      have r0 := e.low.trans hr.1
      have r1 : r ≤ 23.6 := hr.2.trans (e.high.trans (by norm_num))
      have := mul_le_mul r1 hb.2 hβ (by norm_num)
      have q := pow_le_pow_left₀ r0 r1 2
      rcases le_total 0 τ with s | s
      · nlinarith [mul_nonneg s (sq_nonneg r), τ0.1]
      · nlinarith [mul_le_mul_of_nonneg_left q (neg_nonneg.2 s), τ0.2]
    linarith [show 0 ≤ 23.6 * (2.1 / 10 ^ 5) * b by positivity]

theorem Majors.measurable (hH : Majors b b' τ c H) : Measurable fun p : ℝ × (ZMod 32 × ZMod 32) => H (shell p.2.1 p.2.2) p.1 :=
  measurable_from_prod_countable_left fun j => hH.meas (shell j.1 j.2)
theorem Majors.prob (hH : Majors b b' τ c H) : IsProbabilityMeasure (shape H) :=
  have := projLaw_prob 256 1; have := unif_prob (ZMod 32 × ZMod 32)
  (Measure.isProbabilityMeasure_map_iff hH.measurable.aemeasurable).2 inferInstance
theorem Majors.lintegral (hH : Majors b b' τ c H) {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z, G z ∂shape H = mean (Common.unif (ZMod 32 × ZMod 32)) fun j => ∫⁻ u, G (H (shell j.1 j.2) u) ∂projLaw 256 1 := by
  have := projLaw_prob 256 1; have := unif_prob (ZMod 32 × ZMod 32)
  rw [shape, lintegral_map hG hH.measurable, lintegral_prod_symm (fun p : ℝ × (ZMod 32 × ZMod 32) => G (H (shell p.2.1 p.2.2) p.1)) (hG.comp hH.measurable).aemeasurable, Glaze.unif, lintegral_smul_measure, lintegral_count,
    smul_eq_mul, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun j => by rw [unif_apply]
theorem measurable_smear (b : ℝ) : Measurable (smear b) := by unfold smear; fun_prop
theorem Majors.finite (hH : Majors b b' τ c H) (a : ℝ) : IsFiniteMeasure (cover a b c H) := by
  have := hH.prob; have := measurable_smear b
  have : IsProbabilityMeasure (usual (a - c) b H) := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have : IsProbabilityMeasure (odd (a - c) b) := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  constructor
  simp only [cover, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, (two_rpow_ne_top _).lt_top⟩, (two_rpow_ne_top _).lt_top⟩

/-- **One cheater.** -/
theorem one_real {R : Rotation} (hR : R.NearHaar) (k a : Vec 257) (b0 : 0 < b) (hb : ‖k‖ * ‖a‖ ∈ Set.Icc b' b) (τ0 : c ≤ 0.16 ∧ c - 279 * τ ≤ 0.16) (hH : Majors b b' τ c H) (j j' : ZMod 32) (A : ℝ) :
    Below Mono (twisting R) (fun w => A + best (lo (shell (j + w.2.1) (j' + w.2.2))) (hi (shell (j + w.2.1) (j' + w.2.2))) τ
      (⟪k, R.mean w.1.word a⟫ + ∑ i, ∑ t, k i * a t / 2 ^ 13 * err (2 ^ 27) (R.computed w.1.word i t) (w.1.coins i t))) (cover (A + 23.6 * (2.1 / 10 ^ 5) * b) b c H) := by
  intro F hF
  have hβ : 0 ≤ ‖k‖ * ‖a‖ := by positivity
  obtain ⟨k₁, hk, ek⟩ := exists_unit k
  obtain ⟨a₁, ha, ea⟩ := exists_unit a
  have inner (ω) : ⟪k, R.mean ω a⟫ = ‖k‖ * ‖a‖ * ⟪k₁, R.mean ω a₁⟫ := by
    have : R.mean ω (‖a‖ • a₁) = ‖a‖ • R.mean ω a₁ := by
      ext i
      simp only [Rotation.mean, PiLp.smul_apply, smul_eq_mul, mul_sum, mul_left_comm]
    conv_lhs => rw [ek, ea, this, real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
  have weights : ∑ i, ∑ t, (k i * a t / 2 ^ 13) ^ 2 ≤ (b / 2 ^ 13) ^ 2 := by
    simp only [div_pow, mul_pow, ← sum_div, ← mul_sum, ← sum_mul, ← EuclideanSpace.real_norm_sq_eq]
    rw [← mul_pow]
    gcongr; exact hb.2
  set β := ‖k‖ * ‖a‖
  set A' := A + 23.6 * (2.1 / 10 ^ 5) * b
  have ms := measurable_smear b
  have := projLaw_prob 256 1
  have := hH.prob
  let P (s : ZMod 32 × ZMod 32) (y : ℝ) : ℝ≥0∞ := ∫⁻ u, .ofReal (F (A' - c + b * H (shell s.1 s.2) u + smear b y)) ∂projLaw 256 1
  have mP (s) : Measurable (P s) :=
    Measurable.lintegral_prod_right (hF.at (((((hH.meas _).comp measurable_snd).const_mul _).const_add _).add (ms.comp measurable_fst)))
  have step (s : ZMod 32 × ZMod 32) : (mean R.law fun ω => mean (Common.unif (Fin 257 → Fin 257 → Fin (2 ^ 27))) fun x =>
      .ofReal (F (A + best (lo (shell s.1 s.2)) (hi (shell s.1 s.2)) τ
        (⟪k, R.mean ω a⟫ + ∑ i, ∑ t, k i * a t / 2 ^ 13 * err (2 ^ 27) (R.computed ω i t) (x i t))))) ≤
      (1 + 2 ^ (-21.5 : ℝ)) * ∫⁻ y, P s y ∂wait + 2 ^ (-169.9 : ℝ) * ∫⁻ y, .ofReal (F y) ∂odd (A' - c) b := by
    refine (mean_mono _ fun ω _ => smeared (R.computed ω) b0 weights hF (ends (shell_lt s.1 s.2)) _ _).trans ?_
    rw [← lintegral_mean _ _ fun ω => hF.at (ms.const_add _), odd, lintegral_map hF.meas.ennreal_ofReal (ms.const_add _),
      ← lintegral_const_mul _ (mP s), ← lintegral_const_mul _ (hF.at (ms.const_add _)), ← lintegral_add_left ((mP s).const_mul _)]
    refine lintegral_mono fun y => ?_
    simp only [inner, P]
    exact worded hR hk ha hβ hb τ0 hH hF (shell_lt ..) A _
  simp only [twisting, turning, mean_bind', mean_pure']
  calc _ = mean (Common.unif (ZMod 32 × ZMod 32)) fun s => mean R.law fun ω =>
        mean (Common.unif (Fin 257 → Fin 257 → Fin (2 ^ 27))) fun x =>
        .ofReal (F (A + best (lo (shell s.1 s.2)) (hi (shell s.1 s.2)) τ
          (⟪k, R.mean ω a⟫ + ∑ i, ∑ t, k i * a t / 2 ^ 13 * err (2 ^ 27) (R.computed ω i t) (x i t)))) := by
        rw [mean_comm (Common.unif (ZMod 32 × ZMod 32))]
        refine mean_congr _ fun ω _ => ?_
        rw [mean_comm (Common.unif (ZMod 32 × ZMod 32))]
        refine mean_congr _ fun x _ => ?_
        exact mean_unif_equiv (Equiv.addLeft (j, j')) fun s => .ofReal (F (A + best (lo (shell s.1 s.2)) (hi (shell s.1 s.2)) τ
          (⟪k, R.mean ω a⟫ + ∑ i, ∑ t, k i * a t / 2 ^ 13 * err (2 ^ 27) (R.computed ω i t) (x i t))))
    _ ≤ (1 + 2 ^ (-21.5 : ℝ)) * mean (Common.unif (ZMod 32 × ZMod 32)) (fun s => ∫⁻ y, P s y ∂wait) +
        2 ^ (-169.9 : ℝ) * ∫⁻ y, .ofReal (F y) ∂odd (A' - c) b := by
        rw [← mean_mul, ← mean_add_const]
        exact mean_mono _ fun s _ => step s
    _ = _ := by
        rw [cover, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul,
          ← lintegral_mean _ _ mP, usual, lintegral_map hF.meas.ennreal_ofReal (by fun_prop),
          lintegral_prod_symm _ (hF.at (by fun_prop)).aemeasurable]
        congr 2
        exact lintegral_congr fun y => (hH.lintegral (G := fun z => .ofReal (F (A' - c + b * z + smear b y))) (hF.at (by fun_prop))).symm

end Glaze.Game.Joined.Qty
