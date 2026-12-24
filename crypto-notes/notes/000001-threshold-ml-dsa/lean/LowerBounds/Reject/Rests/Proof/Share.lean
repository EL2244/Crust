import LowerBounds.Reject.Rests.Proof.ShareScore
/-! # The rests share the key -/
noncomputable section
namespace LowerBounds.Reject.Rests
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Masked LowerBounds.Reject.Masked.ErrorLate
open scoped ENNReal NNReal InnerProductSpace

namespace Share
variable {T R n M : ℕ} {D : Type} [MeasurableSpace D] {S : Model T R n M D} {τ w : ℝ} {κ : Type} [Fintype κ]

theorem frob_shift (hS : S.Ok τ) (d : D) (x : Euc κ) : frob (lin (scale S) (S.chal d) x) = T * S.base τ * ‖x‖ ^ 2 := by
  rw [frob_lin, (hS.2.2.2.2.2.2 d).1, sum_scale]

theorem half_shift (hS : S.Ok τ) (hb : 0 < S.base τ) (hw : ∀ r, S.weight τ r ≤ w) (hς : τ * w / n ≤ 1 / 2) (d : D) (x : Euc κ)
    (g : Euc (κ × (Fin R × Fin n))) :
    ‖lin (scale S) (S.chal d) x g‖ ^ 2 ≤ frob (lin (scale S) (S.chal d) x) / 2 * ‖g‖ ^ 2 := by
  have hτ := hS.2.2.2.2.2.1
  obtain ⟨r⟩ : Nonempty (Fin R) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [Model.base] at hb
  have hn := (scale_le hτ hb hw r).1
  refine (lin_le (sq_nonneg τ) (stretch_of (sq_nonneg τ) (hS.2.2.2.2.2.2 d).2) (fun r => (scale_le hτ hb hw r).2)
    ((sq_nonneg _).trans (scale_le hτ hb hw r).2) x g).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  rw [frob_lin, (hS.2.2.2.2.2.2 d).1]
  rw [div_le_iff₀ hn] at hς
  have h0 : 0 ≤ (∑ r, scale S r ^ 2) * τ * ‖x‖ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hς h0]

theorem lin_zero {m : ℕ} {s : Fin R → ℝ} {C : Matrix (Fin m) (Fin n) ℝ} (g : Euc (κ × (Fin R × Fin n))) :
    lin s C (0 : Euc κ) g = 0 := by simpa using lin_smul (s := s) (C := C) 0 (0 : Euc κ) g

theorem numbers {δ b V p ε G ζ I₁ I₂ I₃ : ℝ} (hb : 0 < b) (hp : 0 < p) (e : I₁ = I₃ + δ * (I₂ + b * p))
    (h1 : |I₁| ≤ √(ε * p) * (2 * (V * b))) (h2 : |I₂| ≤ √(ε * p) * (2 * b)) (h3 : |I₃| ≤ (2 * √(G * p) + √ζ) * (V * b)) :
    |δ| * (1 - 2 * √(ε / p)) ≤ V * (2 * √(ε / p) + 2 * √(G / p) + √ζ / p) := by
  have r : ∀ a : ℝ, √(a * p) = p * √(a / p) := fun a => by
    rw [show a * p = p ^ 2 * (a / p) by field_simp, sqrt_mul (sq_nonneg p), sqrt_sq hp.le]
  rw [r] at h1 h2 h3
  have h4 : |δ| * (b * p) ≤ |I₁| + |I₃| + |δ| * |I₂| := by
    rw [← abs_of_pos (mul_pos hb hp), ← abs_mul, ← abs_mul, show δ * (b * p) = I₁ - I₃ - δ * I₂ by rw [e]; ring]
    exact (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
  refine le_of_mul_le_mul_right ?_ (mul_pos hb hp)
  have h5 := mul_le_mul_of_nonneg_left h2 (abs_nonneg δ)
  have h6 : V * (2 * √(ε / p) + 2 * √(G / p) + √ζ / p) * (b * p) =
      p * √(ε / p) * (2 * (V * b)) + (2 * (p * √(G / p)) + √ζ) * (V * b) := by field_simp; ring
  rw [h6]
  nlinarith

end Share
open Share

theorem nearShare_of (hE : Energy) : NearShare := by
  intro T R n M D _ S ψ v k τ ε w θ A φ hC hθ hA ha hφ hk ς p V hp
  obtain ⟨good, hg, hζ, hen⟩ := hE T R n M D S ψ v k τ ε w θ hC hθ
  obtain ⟨hS, hT, hb, -, -, hε, -, hw, hς, -⟩ := hC
  have := hS.1
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hN : 0 < φ ⬝ᵥ φ := (sum_nonneg fun _ _ => mul_self_nonneg _).lt_of_ne fun h => by
    rw [dotProduct_self_eq_zero.1 h.symm, dotProduct_zero] at ha; exact zero_ne_one ha
  set L : D → Euc (Fin M ⊕ Fin T) → Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n)) →L[ℝ] Euc (Fin R × Fin n) :=
    fun d x => lin (scale S) (S.chal d) x with hL
  set b := T * S.base τ with hb'
  have b0 : 0 < b := mul_pos hT' hb
  set s := ∑ h ∈ A, v h ⬝ᵥ φ with hs
  set x := ∑ h ∈ A, lift T (v h) with hx
  set u := x + ((1 - s) / (φ ⬝ᵥ φ)) • lift T φ with hu
  have xφ : ⟪x, lift T φ⟫_ℝ = s := by simp only [hx, hs, sum_inner, inner_lift]
  have F0 : 0 ≤ factor v := div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _) hT'.le
  have nx : ‖x‖ ^ 2 ≤ T ^ 2 * factor v := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (sq_sum_le_card_mul_sum_sq.trans ?_)
    rw [factor, sq (T : ℝ), mul_assoc, mul_div_cancel₀ _ hT'.ne']
    simp only [norm_lift]
    exact mul_le_mul (by exact_mod_cast (card_le_univ A).trans_eq (Fintype.card_fin T))
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sum_nonneg fun _ _ => mul_self_nonneg _)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _) hT'.le
  have nx' : ‖x‖ ^ 2 * (φ ⬝ᵥ φ) ≤ T ^ 2 * factor v := (mul_le_of_le_one_right (sq_nonneg _) hφ).trans nx
  have nu : ‖u‖ ^ 2 * (φ ⬝ᵥ φ) ≤ 1 + T ^ 2 * factor v := by
    have : ‖u‖ ^ 2 * (φ ⬝ᵥ φ) = ‖x‖ ^ 2 * (φ ⬝ᵥ φ) + (1 - s ^ 2) := by
      rw [hu, norm_add_sq_real, real_inner_smul_right, xφ, norm_smul, mul_pow, norm_lift, Real.norm_eq_abs, sq_abs]
      field_simp; ring
    nlinarith [sq_nonneg s]
  have V2 : (V * b) ^ 2 = T * b + 2 * (b ^ 2 * (1 + T ^ 2 * factor v)) := by
    rw [mul_pow, sq_sqrt (by positivity), hb']; field_simp
  have Vb : 0 ≤ V * b := mul_nonneg (sqrt_nonneg _) b0.le
  have sec : ∀ {X : Type} [MeasurableSpace X] {ν : Measure X} {G G' : X → Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n))},
      MeasurePreserving G ν (normal _) → MeasurePreserving G' ν (normal _) → ∀ d y', ‖y'‖ ^ 2 * (φ ⬝ᵥ φ) ≤ 1 + T ^ 2 * factor v →
      ∫⁻ ω, ∫⁻ y, ‖⟪total A y + L d y' (G ω), L d (lift T φ) (G' ω)⟫_ℝ‖ₑ ^ 2 ∂normal _ ∂ν ≤ ENNReal.ofReal ((V * b) ^ 2) :=
    fun hG hG' d y' hy => by
      refine (second hG hG' A _ _ (half_shift hS hb hw hς d _) (half_shift hS hb hw hς d _)).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [V2, frob_shift hS, frob_shift hS, norm_lift, ← hb']
      nlinarith [mul_le_mul_of_nonneg_left hφ (mul_pos hT' b0).le, mul_le_mul_of_nonneg_left hy (sq_nonneg b)]
  have mL : ∀ {Z : Type} [MeasurableSpace Z] {d : Z → D} {g : Z → Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n))} (y' : Euc (Fin M ⊕ Fin T)),
      Measurable d → Measurable g → Measurable fun ω => L (d ω) y' (g ω) := fun y' hd hg => by
    have := (measurable_lin hS y').comp (hd.prodMk hg); exact this
  have c0 : (ℝ ∙ lift T φ).starProjection (u - lift T S.key) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, hu,
      inner_add_left, real_inner_smul_left, xφ, inner_lift, inner_lift, ha]
    field_simp; ring
  have m1 : ∀ d g y, L d (u - lift T S.key) (mix (tens _ (ℝ ∙ lift T φ)) g y) = L d (u - lift T S.key) g := fun d g y => by
    simp only [hL, lin_mix, c0, sub_zero, lin_zero, add_zero]
  have m2 : ∀ d g y, L d (lift T φ) (mix (tens _ (ℝ ∙ lift T φ)) g y) = L d (lift T φ) y := fun d g y => by
    simp only [hL, lin_mix, Submodule.starProjection_eq_self_iff.2 (Submodule.mem_span_singleton_self (lift T φ)), sub_self,
      lin_zero, zero_add]
  have join : ∀ d g, L d (lift T S.key) g + L d (u - lift T S.key) g = L d u g := fun d g => by
    simp only [hL, ← lin_add, add_sub_cancel]
  have h1 := late hS hA hN.ne' hε hk (f := fun d o g => ⟪o + L d (u - lift T S.key) g, L d (lift T φ) g⟫_ℝ)
    ((measurable_snd.fst.add (mL _ measurable_fst measurable_snd.snd)).inner (mL _ measurable_fst measurable_snd.snd))
    (fun d o g => by simp only [m1, m2, ← ContinuousLinearMap.adjoint_inner_left]; exact line _) Vb
    (fun d => by
      have := sec (MeasurePreserving.id _) (MeasurePreserving.id _) d u nu
      simpa only [add_assoc, ← join, id] using this)
    (fun d => by
      have := sec (Gap.preserving_mixed (tens _ (ℝ ∙ lift T φ))) Gap.preserving_first d u nu
      rw [lintegral_prod _ (Measurable.lintegral_prod_right' (f := fun q : (_ × _) × Euc (Fin T × (Fin R × Fin n)) =>
        ‖⟪total A q.2 + L d u (mix (tens _ (ℝ ∙ lift T φ)) q.1.1 q.1.2), L d (lift T φ) q.1.1⟫_ℝ‖ₑ ^ 2)
        (((((measurable_total A).comp measurable_snd).add (mL u measurable_const ((measurable_mix _).comp measurable_fst))).inner
          (mL _ measurable_const measurable_fst.fst)).enorm.pow_const 2)).aemeasurable] at this
      simpa only [add_assoc, ← join, m1] using this)
  have cen := fun d => centred (L d (lift T φ)) (half_shift hS hb hw hς d _) hN (b := b) (by rw [frob_shift hS, norm_lift])
  have h2 := late hS hA hN.ne' hε hk (f := fun d _ g => ‖L d (lift T φ) g‖ ^ 2 / (φ ⬝ᵥ φ) - b)
    ((((mL _ measurable_fst measurable_snd.snd).norm.pow_const 2).div_const _).sub_const _)
    (fun d o g => by simp only [m2]; exact (cen d).1) b0.le (fun d => by simpa using (cen d).2) (fun d => by simpa using (cen d).2)
  have tot : ∀ d g y, ⟪copies A (L d (lift T φ) g), y + ((fr S ψ v).B d).adjoint g⟫_ℝ = ⟪total A y + L d x g, L d (lift T φ) g⟫_ℝ :=
    fun d g y => by
      rw [← inner_total]
      congr 1
      ext c
      simp only [total, hx, hL, lin_sum, ← row_shift S ψ v, PiLp.add_apply, sum_add_distrib, WithLp.ofLp_sum, Finset.sum_apply, row]
  have ma : Measurable fun p : (D × Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n))) × Euc (Fin T × (Fin R × Fin n)) =>
      S.acc p.1.1 (S.hiddenOf p.1.2) (S.piecesOf p.2) := by
    have := hS.2.2.1.comp ((measurable_fst (α := D × Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n)))
      (β := Euc (Fin T × (Fin R × Fin n)))).fst.prodMk ((S.preserving_hiddenOf.measurable.comp measurable_fst.snd).prodMk
        (S.preserving_piecesOf.measurable.comp measurable_snd)))
    exact this
  have mt : ∀ y', Measurable fun p : (D × Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n))) × Euc (Fin T × (Fin R × Fin n)) =>
      ⟪total A p.2 + L p.1.1 y' p.1.2, L p.1.1 (lift T φ) p.1.2⟫_ℝ := fun y' =>
    (((measurable_total A).comp measurable_snd).add (mL _ measurable_fst.fst measurable_fst.snd)).inner
      (mL _ measurable_fst.fst measurable_fst.snd)
  have all : ∀ y', ‖y'‖ ^ 2 * (φ ⬝ᵥ φ) ≤ 1 + T ^ 2 * factor v → ∫⁻ ω : D × _, ∫⁻ y,
      ‖⟪total A y + L ω.1 y' ω.2, L ω.1 (lift T φ) ω.2⟫_ℝ‖ₑ ^ 2 ∂normal _ ∂S.data.prod (normal _) ≤
        ENNReal.ofReal ((V * b) ^ 2) := fun y' hy => by
    rw [lintegral_prod _ ((mt y').enorm.pow_const 2).lintegral_prod_right'.aemeasurable]
    exact (lintegral_mono (g := fun _ => ENNReal.ofReal ((V * b) ^ 2)) fun d =>
      sec (MeasurePreserving.id _) (MeasurePreserving.id _) d y' hy).trans (by simp)
  have mB := (measurable_B S (chain ψ) (fun h => lift T (v h)) hS.2.1).2
  have h3 := score (S.data.prod (normal _)) (a := fun ω y => S.acc ω.1 (S.hiddenOf ω.2) (S.piecesOf y)) ma
    (fun _ _ => hS.2.2.2.1 _ _ _) mB (c := fun ω => copies A (L ω.1 (lift T φ) ω.2))
    ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun q => by
      split_ifs
      · exact (measurable_pi_apply q.2).comp ((WithLp.measurable_ofLp 2 _).comp (mL _ measurable_fst measurable_snd))
      · exact measurable_const)) hg (ζ := rare k T n w ς θ) (sqrt_nonneg (gap k T (factor v) w ς θ * ε * p)) Vb
    (by
      rw [Measure.prod_apply hg.compl]
      exact (lintegral_mono (g := fun _ => ENNReal.ofReal (rare k T n w ς θ)) hζ).trans (by simp))
    (by
      refine (lintegral_prod_le _).trans (le_trans (le_of_eq ?_) (hen.trans ?_))
      · simp only [Frame.dens, ErrorEarly.ratio_eq]; rfl
      · rw [← ENNReal.ofReal_toReal (pass_ne hS), ← ENNReal.ofReal_mul' ENNReal.toReal_nonneg, Real.sq_sqrt', mul_assoc]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two))
    (by simp only [tot]; exact all x (by linarith))
    (by simpa only [hL, lin_zero, add_zero, inner_total] using all 0 (by simpa using by positivity))
  refine numbers b0 hp ?_ h1 h2 h3
  have int : ∀ {f : (D × Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n))) × Euc (Fin T × (Fin R × Fin n)) → ℝ}, Measurable f →
      ∫⁻ ω, ∫⁻ y, ‖f (ω, y)‖ₑ ^ 2 ∂normal _ ∂S.data.prod (normal _) ≠ ∞ → Integrable (fun p =>
        (S.acc p.1.1 (S.hiddenOf p.1.2) (S.piecesOf p.2) : ℝ) * f p) ((S.data.prod (normal _)).prod (normal _)) := fun hf h => by
    rw [← lintegral_prod _ (hf.enorm.pow_const 2).aemeasurable] at h
    simp only [enorm_sq] at h
    exact ((memLp_of_sq hf h).integrable one_le_two).bdd_mul (c := 1) ma.coe_nnreal_real.aestronglyMeasurable
      (ae_of_all _ fun p => by simpa using hS.2.2.2.1 _ _ _)
  have m3 : Measurable fun ω : D × Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n)) => ‖L ω.1 (lift T φ) ω.2‖ ^ 2 / (φ ⬝ᵥ φ) - b :=
    (((mL _ measurable_fst measurable_snd).norm.pow_const 2).div_const _).sub_const _
  have i3 := int (mt x) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (all x (by linarith)))
  have i2 := int (f := fun p => ‖L p.1.1 (lift T φ) p.1.2‖ ^ 2 / (φ ⬝ᵥ φ) - b) (m3.comp measurable_fst) (by
    simp only [lintegral_const, measure_univ, mul_one]
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := b ^ 2)) ((lintegral_prod_le _).trans ?_)
    exact (lintegral_mono (g := fun _ => ENNReal.ofReal (b ^ 2)) fun d => (cen d).2).trans (by simp))
  have i1 := int (f := fun _ => b) measurable_const (by simp [enorm_sq])
  have ep : ∫ q, (S.acc q.1.1 (S.hiddenOf q.1.2) (S.piecesOf q.2) : ℝ) * b ∂(S.data.prod (normal
      ((Fin M ⊕ Fin T) × (Fin R × Fin n)))).prod (normal _) = b * p := by
    rw [integral_mul_const, mul_comm]
    refine congrArg _ ((integral_toReal ma.coe_nnreal_ennreal.aemeasurable (ae_of_all _ fun _ => ENNReal.coe_lt_top)).trans
      (congrArg _ ?_))
    rw [lintegral_prod _ ma.coe_nnreal_ennreal.aemeasurable,
      lintegral_prod _ ma.coe_nnreal_ennreal.lintegral_prod_right'.aemeasurable]
    exact ErrorEarly.pass_eq (X := chain ψ) (Ξ := fun h => lift T (v h)) hS
  simp only [tot]
  rw [← ep, ← integral_add i2 i1, ← integral_const_mul]
  refine (integral_congr_ae (ae_of_all _ fun q => ?_)).trans (integral_add i3 ((i2.add i1).const_mul (1 - s)))
  have : L q.1.1 u q.1.2 = L q.1.1 x q.1.2 + ((1 - s) / (φ ⬝ᵥ φ)) • L q.1.1 (lift T φ) q.1.2 := by
    simp only [hL, hu, lin_add, lin_smul]
  have j : lin (scale S) (S.chal q.1.1) (lift T S.key) q.1.2 + L q.1.1 (u - lift T S.key) q.1.2 = _ := join q.1.1 q.1.2
  simp only [add_assoc, j, this, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, Pi.add_apply]
  ring

end LowerBounds.Reject.Rests
