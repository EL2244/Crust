import Ml87.Glaze.Centred.Game.Proof.Figures.Coins
-- A copy of `Glaze.Centred.Game.Proof.Figures.OneCheater` at the constants of ML-DSA-87.
/-! # One cheater, on the real scale -/
noncomputable section
namespace Glaze.Game.Qty
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical Function
open Finset hiding image
open scoped ENNReal NNReal RealInnerProductSpace

/-- What the proof reads of the ends of a shell. -/
structure Ends (l h : ℝ) : Prop where
  low : 0 ≤ l
  le : l ≤ h
  high : h ≤ 24163 / 1024
  gap : h ≤ l + 5478 / 1024
theorem shell_lt (j j' : ZMod 32) : shell j j' < 63 := by
  have := j'.val_lt
  unfold shell
  split_ifs <;> omega
theorem ends {s : ℕ} (hs : s < 63) : Ends (lo s) (hi s) := by
  obtain ⟨a, b, c⟩ := (by decide +kernel : ∀ s < 63, lowTable.getD s 0 ≤ highTable.getD s 0 ∧ highTable.getD s 0 ≤ 24163 ∧
    highTable.getD s 0 ≤ lowTable.getD s 0 + 5478) s hs
  have a : (lowTable.getD s 0 : ℝ) ≤ highTable.getD s 0 := by exact_mod_cast a
  have b : (highTable.getD s 0 : ℝ) ≤ 24163 := by exact_mod_cast b
  have c : (highTable.getD s 0 : ℝ) ≤ lowTable.getD s 0 + 5478 := by exact_mod_cast c
  exact ⟨by unfold lo; positivity, by unfold lo hi; linarith, by unfold hi; linarith, by unfold lo hi; linarith⟩

variable {l h : ℝ}
theorem excess_pos {x : ℝ} (hx : 0 ≤ x) : excess l h x = h * x := by
  rw [excess, max_eq_left hx, max_eq_right (neg_nonpos.2 hx), mul_zero, sub_zero]
theorem excess_neg {x : ℝ} (hx : 0 ≤ x) : excess l h (-x) = -(l * x) := by
  rw [excess, neg_neg, max_eq_left hx, max_eq_right (neg_nonpos.2 hx), mul_zero, zero_sub]
theorem excess_max (hl : l ≤ h) (x : ℝ) : excess l h x = max (l * x) (h * x) := by
  rcases le_total 0 x with hx | hx
  · rw [excess_pos hx, max_eq_right (mul_le_mul_of_nonneg_right hl hx)]
  · rw [← neg_neg x, excess_neg (neg_nonneg.2 hx), neg_neg, mul_neg, neg_neg, max_eq_left (mul_le_mul_of_nonpos_right hl hx)]
theorem excess_add (hl : l ≤ h) (x y : ℝ) : excess l h (x + y) ≤ excess l h x + excess l h y := by
  simp only [excess_max hl, mul_add]
  exact max_le (add_le_add (le_max_left ..) (le_max_left ..)) (add_le_add (le_max_right ..) (le_max_right ..))
theorem excess_mul (hl : l ≤ h) {β : ℝ} (hβ : 0 ≤ β) (x : ℝ) : excess l h (β * x) = β * excess l h x := by
  simp only [excess_max hl, mul_max_of_nonneg _ _ hβ, mul_left_comm β]
theorem excess_mono (e : Ends l h) : Monotone (excess l h) := fun x y hxy => by
  simp only [excess_max e.le]
  exact max_le_max (mul_le_mul_of_nonneg_left hxy e.low) (mul_le_mul_of_nonneg_left hxy (e.low.trans e.le))
theorem excess_continuous : Continuous (excess l h) := by unfold excess; fun_prop
theorem Tame.meas (F : ℝ → ℝ) (hF : Tame F) : Measurable F := hF.cx.meas
theorem Tame.at {X : Type} [MeasurableSpace X] {F : ℝ → ℝ} (hF : Tame F) {f : X → ℝ} (hf : Measurable f) :
    Measurable fun x => ENNReal.ofReal (F (f x)) := (hF.meas.comp hf).ennreal_ofReal
theorem Tame.le {F : ℝ → ℝ} (hF : Tame F) {x y : ℝ} (hxy : x ≤ y) : ENNReal.ofReal (F x) ≤ .ofReal (F y) :=
  ENNReal.ofReal_le_ofReal (hF.2.1 hxy)
theorem Tame.excess {F : ℝ → ℝ} (hF : Tame F) (hl : l ≤ h) (A ξ : ℝ) : Cx fun x => F (A + excess l h (ξ + x)) := by
  refine ⟨⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩, fun _ => hF.2.2.1 _⟩
  refine le_trans (hF.2.1 ?_) (hF.1.2 (Set.mem_univ _) (Set.mem_univ _) hs ht hst)
  have := excess_add hl (s * (ξ + x)) (t * (ξ + y))
  rw [excess_mul hl hs, excess_mul hl ht, show s * (ξ + x) + t * (ξ + y) = (s + t) * ξ + (s * x + t * y) by ring, hst, one_mul] at this
  have e : A = s * A + t * A := by rw [← add_mul, hst, one_mul]
  simp only [smul_eq_mul]
  linarith
/-- A pair of points that is spread less and has no larger sum gives a smaller sum of values. -/
theorem Tame.pair {F : ℝ → ℝ} (hF : Tame F) {x x' y y' : ℝ} (h1 : x' ≤ x) (h2 : x ≤ y) (h3 : x + x' ≤ y + y') :
    F x + F x' ≤ F y + F y' := by
  have m : F (x + x' - y) ≤ F y' := hF.2.1 (by linarith)
  rcases eq_or_lt_of_le (show x + x' - y ≤ y by linarith) with e | lt
  · have a : x = y := by linarith
    have b : F x' ≤ F y' := hF.2.1 (by linarith)
    rw [a]; linarith
  have d : 0 < y - (x + x' - y) := sub_pos.2 lt
  have t0 : 0 ≤ (y - x) / (y - (x + x' - y)) := div_nonneg (by linarith) d.le
  have t1 : 0 ≤ (y - x') / (y - (x + x' - y)) := div_nonneg (by linarith) d.le
  have t : (y - x) / (y - (x + x' - y)) + (y - x') / (y - (x + x' - y)) = 1 := by field_simp; ring
  have a := hF.1.2 (Set.mem_univ (x + x' - y)) (Set.mem_univ y) t0 t1 t
  have b := hF.1.2 (Set.mem_univ (x + x' - y)) (Set.mem_univ y) t1 t0 ((add_comm _ _).trans t)
  simp only [smul_eq_mul] at a b
  rw [show (y - x) / (y - (x + x' - y)) * (x + x' - y) + (y - x') / (y - (x + x' - y)) * y = x by field_simp; ring] at a
  rw [show (y - x') / (y - (x + x' - y)) * (x + x' - y) + (y - x) / (y - (x + x' - y)) * y = x' by field_simp; ring] at b
  have := congrArg (· * F y) t
  have := congrArg (· * F (x + x' - y)) t
  simp only [add_mul, one_mul] at *
  linarith

instance (b : ℝ) : IsProbabilityMeasure (blur b) := (Measure.isProbabilityMeasure_map_iff excess_continuous.measurable.aemeasurable).2 inferInstance
theorem bare_facts : IsProbabilityMeasure bare ∧ 0 ≤ ∫ y, y ∂bare ∧ ∃ M, ∀ᵐ y ∂bare, |y| ≤ M := by
  obtain ⟨a, b, c⟩ := excessMean 256 1 (ZMod 32 × ZMod 32) (fun j => lo (shell j.1 j.2)) (fun j => hi (shell j.1 j.2)) zero_le_one
    fun j => ⟨(ends (shell_lt ..)).low, (ends (shell_lt ..)).le⟩
  exact ⟨a, b, _, c⟩
instance : IsProbabilityMeasure bare := bare_facts.1
instance (b : ℝ) : IsProbabilityMeasure (worst b) := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
instance (b : ℝ) : IsProbabilityMeasure (extreme b) := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
instance (b : ℝ) : IsFiniteMeasure (cover b) := by
  have t (x : ℝ) : (2 : ℝ≥0∞) ^ x ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero two_ne_zero ENNReal.ofNat_ne_top
  constructor
  simp only [cover, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, (t _).lt_top⟩, (t _).lt_top⟩

variable {F : ℝ → ℝ} {b β : ℝ}
/-- A value below the normal one in convex order adds at most the blur. -/
theorem blurred {α : Type} {p : PMF α} {G : α → ℝ} (hG : Below Cx p G (gaussianReal 0 (π / 2 * (b / 2 ^ 14) ^ 2).toNNReal))
    (hF : Tame F) (e : Ends l h) (A ξ : ℝ) :
    mean p (fun x => .ofReal (F (A + excess l h (ξ + G x)))) ≤ ∫⁻ y, .ofReal (F (A + excess l h ξ + y)) ∂blur b := by
  have m : Measurable fun y => ENNReal.ofReal (F (A + excess l h ξ + excess l h y)) :=
    hF.at (excess_continuous.measurable.const_add _)
  refine (hG _ (hF.excess e.le A ξ)).trans ((lintegral_mono fun y => hF.le ?_).trans
    ((sym_le (gaussian_neg _) m (hF.at (excess_continuous.measurable.const_add _)) fun r hr => ?_).trans_eq
      (lintegral_map (hF.at (measurable_const_add _)) excess_continuous.measurable).symm))
  · rw [add_assoc]
    exact add_le_add le_rfl (excess_add e.le ..)
  · have p := hF.2.2.1
    obtain ⟨e1, e2, e3, e4⟩ := e
    rw [← ENNReal.ofReal_add (p _) (p _), ← ENNReal.ofReal_add (p _) (p _), excess_pos hr, excess_pos hr, excess_neg hr, excess_neg hr]
    exact ENNReal.ofReal_le_ofReal (hF.pair (by nlinarith) (by nlinarith) (by nlinarith))
/-- The word of the rotation, by the tails of the inner product. -/
theorem worded {R : Rotation} (hR : R.NearHaar) {k a : Vec 257} (hk : ‖k‖ = 1) (ha : ‖a‖ = 1) (hβ : 0 ≤ β) (hb : β ≤ b)
    (hF : Tame F) (e : Ends l h) (y : ℝ) :
    mean R.law (fun ω => .ofReal (F (0.0036003 + excess l h (β * ⟪k, R.mean ω a⟫) + y))) ≤
      (1 + 2 ^ (-21.5 : ℝ)) * ∫⁻ u, .ofReal (F (margin b + β * excess l h u + y)) ∂projLaw 256 1 +
        2 ^ (-169.9 : ℝ) * .ofReal (F (margin b + 23.6 * (1 + 2⁻¹ ^ 16) * b + y)) := by
  obtain ⟨e1, e2, e3, e4⟩ := id e
  have hh : h * β ≤ 23.6 * b := mul_le_mul (by linarith) hb hβ (by norm_num)
  refine (layers R.law (fun ω => ⟪k, R.mean ω a⟫) (projLaw 256 1) _ _ _ (1 + 2⁻¹ ^ 16) (fun ω hω => ?_) (hR.tails k a hk ha)
    (h := fun x => F (0.0036003 + excess l h (β * x) + y)) (fun x x' hx => hF.2.1 ?_) fun _ => hF.2.2.1 _).trans
    (add_le_add (mul_le_mul_right (lintegral_mono fun u => hF.le ?_) _) (mul_le_mul_right (hF.le ?_) _))
  · have := hR.norm ω hω a
    rw [ha, mul_one] at this
    exact (real_inner_le_norm _ _).trans (by rwa [hk, one_mul])
  · have := excess_mono e (mul_le_mul_of_nonneg_left hx hβ)
    linarith
  · have := excess_add e2 (β * u) (β * (2.1 / 10 ^ 5))
    rw [excess_mul e2 hβ, excess_pos (by positivity : 0 ≤ β * (2.1 / 10 ^ 5))] at this
    rw [mul_add, margin]
    linarith
  · rw [excess_pos (by positivity), margin]
    linarith
/-- The shell by its chance, and the weight to the top. -/
theorem shelled (hβ : 0 ≤ β) (hb : β ≤ b) (hF : Tame F) (A : ℝ) :
    mean (Common.unif (ZMod 32 × ZMod 32)) (fun j => ∫⁻ u, .ofReal (F (A + β * excess (lo (shell j.1 j.2)) (hi (shell j.1 j.2)) u))
      ∂projLaw 256 1) ≤ ∫⁻ z, .ofReal (F (A + b * z)) ∂bare := by
  obtain ⟨-, pos, M, hM⟩ := bare_facts
  have := projLaw_prob 256 1
  have := unif_prob (ZMod 32 × ZMod 32)
  have i (γ : ℝ) : ∫⁻ z, .ofReal (F (A + γ * z)) ∂bare = .ofReal (∫ z, F (A + γ * z) ∂bare) := by
    refine (ofReal_integral_eq_lintegral_ofReal (integrable_comp_bdd (continuous_of_convexOn hF.1) (by fun_prop)
      (R := |A| + |γ| * M) ?_) (.of_forall fun _ => hF.2.2.1 _)).symm
    filter_upwards [hM] with z hz
    exact (abs_add_le ..).trans (by rw [abs_mul]; gcongr)
  refine le_trans (le_of_eq ?_) ((i β).trans_le ((ENNReal.ofReal_le_ofReal (one_top hM pos hβ hb hF.1 hF.2.1)).trans_eq (i b).symm))
  have hE : Measurable fun p : ℝ × (ZMod 32 × ZMod 32) => excess (lo (shell p.2.1 p.2.2)) (hi (shell p.2.1 p.2.2)) p.1 := by
    unfold excess
    exact (((measurable_of_finite fun j : ZMod 32 × ZMod 32 => hi (shell j.1 j.2)).comp measurable_snd).mul (by fun_prop)).sub
      (((measurable_of_finite fun j : ZMod 32 × ZMod 32 => lo (shell j.1 j.2)).comp measurable_snd).mul (by fun_prop))
  rw [bare, excessLaw, lintegral_map (hF.at (by fun_prop)) hE,
    lintegral_prod_symm _ (hF.at ((hE.const_mul β).const_add A)).aemeasurable, Glaze.unif, lintegral_smul_measure, lintegral_count,
    smul_eq_mul, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun j => by rw [unif_apply]

theorem exists_unit (v : Vec 257) : ∃ u : Vec 257, ‖u‖ = 1 ∧ v = ‖v‖ • u := by
  rcases eq_or_ne v 0 with rfl | h
  · exact ⟨EuclideanSpace.single 0 1, by simp, by simp⟩
  · exact ⟨‖v‖⁻¹ • v, norm_smul_inv_norm h, by rw [smul_inv_smul₀ (norm_ne_zero_iff.2 h)]⟩
/-- **One cheater.** -/
theorem one_real {R : Rotation} (hR : R.NearHaar) (k a : Vec 257) (hb : ‖k‖ * ‖a‖ ≤ b) (j j' : ZMod 32) :
    Below Tame R.twist (fun w => 0.0036003 + excess (lo (shell (j + w.shift) (j' + w.shift'))) (hi (shell (j + w.shift) (j' + w.shift')))
      (⟪k, R.mean w.word a⟫ + ∑ i, ∑ t, k i * a t / 2 ^ 14 * slip (2 ^ 26) (R.computed w.word i t) (w.coins i t))) (cover b) := by
  intro F hF
  have hβ : 0 ≤ ‖k‖ * ‖a‖ := by positivity
  obtain ⟨k₁, hk, ek⟩ := exists_unit k
  obtain ⟨a₁, ha, ea⟩ := exists_unit a
  have inner (ω) : ⟪k, R.mean ω a⟫ = ‖k‖ * ‖a‖ * ⟪k₁, R.mean ω a₁⟫ := by
    have : R.mean ω (‖a‖ • a₁) = ‖a‖ • R.mean ω a₁ := by
      ext i
      simp only [Rotation.mean, PiLp.smul_apply, smul_eq_mul, mul_sum, mul_left_comm]
    conv_lhs => rw [ek, ea, this, real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
  have weights : ∑ i, ∑ t, (k i * a t / 2 ^ 14) ^ 2 ≤ (b / 2 ^ 14) ^ 2 := by
    simp only [div_pow, mul_pow, ← sum_div, ← mul_sum, ← sum_mul, ← EuclideanSpace.real_norm_sq_eq]
    rw [← mul_pow]
    gcongr
  set β := ‖k‖ * ‖a‖
  let P (s : ZMod 32 × ZMod 32) (y : ℝ) : ℝ≥0∞ :=
    ∫⁻ u, .ofReal (F (margin b + y + β * excess (lo (shell s.1 s.2)) (hi (shell s.1 s.2)) u)) ∂projLaw 256 1
  have := projLaw_prob 256 1
  have mP (s) : Measurable (P s) :=
    Measurable.lintegral_prod_right (hF.at ((measurable_fst.const_add _).add ((excess_continuous.measurable.comp measurable_snd).const_mul _)))
  have step (s : ZMod 32 × ZMod 32) : (mean R.law fun ω => mean (Common.unif (Fin 257 → Fin 257 → Fin (2 ^ 26))) fun x =>
      .ofReal (F (0.0036003 + excess (lo (shell s.1 s.2)) (hi (shell s.1 s.2))
        (⟪k, R.mean ω a⟫ + ∑ i, ∑ t, k i * a t / 2 ^ 14 * slip (2 ^ 26) (R.computed ω i t) (x i t))))) ≤
      (1 + 2 ^ (-21.5 : ℝ)) * ∫⁻ y, P s y ∂blur b + 2 ^ (-169.9 : ℝ) * ∫⁻ y, .ofReal (F y) ∂extreme b := by
    have e := ends (shell_lt s.1 s.2)
    refine (mean_mono _ fun ω _ => blurred (coins_below (R.computed ω) _ weights) hF e _ _).trans ?_
    rw [← lintegral_mean _ _ fun ω => hF.at (measurable_const_add _), extreme, lintegral_map hF.meas.ennreal_ofReal (by fun_prop),
      ← lintegral_const_mul _ (mP s), ← lintegral_const_mul _ (hF.at (measurable_const_add _)),
      ← lintegral_add_left ((mP s).const_mul _)]
    refine lintegral_mono fun y => ?_
    simp only [inner, P, add_right_comm (margin b) y]
    exact worded hR hk ha hβ hb hF e y
  simp only [Rotation.twist, mean_bind', mean_pure']
  calc _ = mean (Common.unif (ZMod 32 × ZMod 32)) fun s => mean R.law fun ω =>
        mean (Common.unif (Fin 257 → Fin 257 → Fin (2 ^ 26))) fun x =>
        .ofReal (F (0.0036003 + excess (lo (shell s.1 s.2)) (hi (shell s.1 s.2))
          (⟪k, R.mean ω a⟫ + ∑ i, ∑ t, k i * a t / 2 ^ 14 * slip (2 ^ 26) (R.computed ω i t) (x i t)))) := by
        rw [mean_comm (Common.unif (ZMod 32 × ZMod 32))]
        refine mean_congr _ fun ω _ => ?_
        rw [mean_comm (Common.unif (ZMod 32 × ZMod 32))]
        refine mean_congr _ fun x _ => ?_
        rw [← mean_unif_equiv (Equiv.addLeft (j, j')), mean_unif_prod]
        rfl
    _ ≤ (1 + 2 ^ (-21.5 : ℝ)) * mean (Common.unif (ZMod 32 × ZMod 32)) (fun s => ∫⁻ y, P s y ∂blur b) +
        2 ^ (-169.9 : ℝ) * ∫⁻ y, .ofReal (F y) ∂extreme b := by
        rw [← mean_mul, ← mean_add_const]
        exact mean_mono _ fun s _ => step s
    _ ≤ _ := by
        rw [cover, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul,
          ← lintegral_mean _ _ mP, worst, lintegral_map hF.meas.ennreal_ofReal (by fun_prop),
          lintegral_prod_symm _ (hF.at (by fun_prop)).aemeasurable]
        refine add_le_add (mul_le_mul_right (lintegral_mono fun y => ?_) _) le_rfl
        simpa only [P, add_right_comm (margin b) y] using shelled hβ hb hF (margin b + y)

end Glaze.Game.Qty
