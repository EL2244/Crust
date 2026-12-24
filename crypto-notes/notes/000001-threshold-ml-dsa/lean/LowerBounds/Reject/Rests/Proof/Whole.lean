import LowerBounds.Reject.Rests.Proof.Kinds
/-! # The steps, joined -/
noncomputable section
namespace LowerBounds.Reject.Rests
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Masked
open scoped ENNReal NNReal InnerProductSpace

theorem measurable_keep (K : ℝ) : Measurable (keep K) := by
  have := Early.measurable_tail
  unfold keep above
  fun_prop

theorem wholeRoot_of (hP : Point) (hK : KeepMean) : WholeRoot := by
  intro T R n M D _ S ψ v k τ ε w K θ hI hK1 hθ ς x hx
  obtain ⟨good, mg, hz, he⟩ := energy_holds T R n M D S ψ v k τ ε w θ hI hθ
  obtain ⟨hS, hT, hb, hr, -, hε, -, hw, h1, h2⟩ := hI
  have := hS.1
  have hτ := hS.2.2.2.2.2.1
  obtain ⟨hn, r₀, -⟩ := Final.exists_weight hb.ne'
  have : Nonempty (Fin R × Fin n) := ⟨r₀, ⟨0, by exact_mod_cast hn⟩⟩
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hV : ∀ h, 1 ≤ v h ⬝ᵥ v h := fun h => by
    have := real_inner_mul_inner_self_le (lift T (v h)) (lift T (ψ h))
    rw [inner_lift, inner_lift, inner_lift, (hr h).2.2 h, if_pos rfl] at this
    nlinarith [(hr h).2.1, (norm_lift (T := T) (v h)) ▸ sq_nonneg ‖lift T (v h)‖]
  have hF : 1 ≤ factor v := by
    rw [factor, one_le_div hT']
    simpa using sum_le_sum fun h (_ : h ∈ univ) => hV h
  have w0 : 0 < w := by
    have := sum_le_sum fun r (_ : r ∈ univ) => hw r
    rw [show ∑ r, S.weight τ r = 1 by simp only [Model.weight, ← sum_div]; exact div_self hb.ne', sum_const, nsmul_eq_mul] at this
    exact not_le.1 fun h => by linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) #(univ : Finset (Fin R))) h]
  have ς0 : 0 < ς := by positivity
  have G0 : 0 < gap k T (factor v) w ς θ := by
    have : 0 < 1 + θ * (factor v - 1) := by nlinarith
    have : 0 < 1 - ς := by linarith
    have : 0 < 1 - w := by linarith
    cases k <;> simp only [gap] <;> positivity
  have z0 : 0 ≤ rare k T n w ς θ := by cases k <;> simp only [rare] <;> positivity
  have x0 : 0 < x := by positivity
  set ω : Fin T → ℝ := fun h => √(v h ⬝ᵥ v h / (T * factor v)) with hω
  have ω2 : ∀ h, ω h ^ 2 = v h ⬝ᵥ v h / (T * factor v) := fun h => sq_sqrt (by have := hV h; positivity)
  have ω0 : ∀ h, 0 < ω h := fun h => sqrt_pos.2 (by have := hV h; positivity)
  have ω1 : ∑ h, ω h ^ 2 = 1 := by
    simp only [ω2, ← sum_div]
    rw [factor, mul_div_cancel₀ _ hT'.ne'] at *
    exact div_self (sum_pos (fun h _ => one_pos.trans_le (hV h)) ⟨⟨0, hT⟩, mem_univ _⟩).ne'
  have eB : weightOf K ω = weightSq K v := by simp only [weightOf, weightSq, share, ω2, sum_div]
  set U := kept K (T ^ 2 * factor v * S.base τ) ς with hU
  have U0 : 0 ≤ U := integral_nonneg fun _ => by unfold keep; positivity
  have mean : ∀ d h, ∫⁻ g, ENNReal.ofReal (keep K (‖row h (((fr S ψ v).B d).adjoint g)‖ / ω h)) ∂normal _ ≤ ENNReal.ofReal U :=
    fun d h => by
      have fr1 : frob (lin (scale S) (S.chal d) ((ω h)⁻¹ • lift T (v h))) = T ^ 2 * factor v * S.base τ := by
        have := hV h
        rw [frob_lin, (hS.2.2.2.2.2.2 d).1, sum_scale, norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs, ω2,
          norm_lift]
        field_simp
      refine le_trans (le_of_eq (lintegral_congr fun g => ?_)) (hK _ _ (lin (scale S) (S.chal d) ((ω h)⁻¹ • lift T (v h))) K _ ς
        (by linarith) (by positivity) ς0 fr1.ge fun y => ?_)
      · rw [row_shift, lin_smul, norm_smul, norm_inv, Real.norm_of_nonneg (ω0 h).le, div_eq_inv_mul]
      · refine (lin_le (sq_nonneg τ) (stretch_of (sq_nonneg _) (hS.2.2.2.2.2.2 d).2) (fun r => (scale_le hτ hb hw r).2)
          (by positivity) _ y).trans_eq ?_
        rw [frob_lin, (hS.2.2.2.2.2.2 d).1]
        simp only [ς]; field_simp
  set c := ENNReal.ofReal ((1 + √(weightSq K v)) ^ 2 / (2 * x)) with hc
  set E : D × Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n)) → ℝ≥0∞ :=
    good.indicator fun p => ∑ h, moved (rows _ {h}) fun z => √((fr S ψ v).dens p.1 z p.2) with hE
  have mE : Measurable E := (Finset.measurable_sum _ fun h _ => measurable_moves hS h).indicator mg
  have at_d : ∀ d, ∫⁻ g, ∫⁻ z, ENNReal.ofReal ((fr S ψ v).dens d z g) ∂normal _ ∂normal _ ≤
      ENNReal.ofReal (U / (1 - x) + rare k T n w ς θ) + c * ∫⁻ g, E (d, g) ∂normal _ := fun d => by
    have mb : MeasurableSet {g | (d, g) ∉ good} := (measurable_prodMk_left mg).compl
    have mk : ∀ h, Measurable fun g => ENNReal.ofReal (keep K (‖row h (((fr S ψ v).B d).adjoint g)‖ / ω h)) := fun h => by
      simp only [row_shift]
      have := ((measurable_keep K).comp
        ((lin (scale S) (S.chal d) (lift T (v h))).measurable.norm.div_const (ω h))).ennreal_ofReal
      exact this
    have ms := (Finset.measurable_sum univ fun h _ => (mk h).const_mul (ENNReal.ofReal (ω h ^ 2))).const_mul
      (ENNReal.ofReal (1 / (1 - x)))
    refine (lintegral_mono (g := fun g => (ENNReal.ofReal (1 / (1 - x)) * ∑ h, ENNReal.ofReal (ω h ^ 2) *
      ENNReal.ofReal (keep K (‖row h (((fr S ψ v).B d).adjoint g)‖ / ω h)) + {g | (d, g) ∉ good}.indicator 1 g) + c * E (d, g))
      fun g => ?_).trans ?_
    · by_cases hg : (d, g) ∈ good
      · have := hP T _ ω (((fr S ψ v).B d).adjoint g) (fun z => (fr S ψ v).dens d z g) K x ω0 ω1
          (ErrorLate.meas_dens hS measurable_const measurable_id measurable_const)
          (fun z => ⟨dens_nonneg d z g, dens_le hS d z g⟩) hK1 x0 hx
        rw [eB] at this
        simp only [hE, Set.indicator_of_mem hg]
        exact this.trans (add_le_add_left le_self_add _)
      · simp only [Set.indicator_of_mem (s := {g | (d, g) ∉ good}) hg, Pi.one_apply]
        exact (mass_le hS d g).trans (le_add_self.trans le_self_add)
    have m1 : Measurable fun g => c * E (d, g) := (mE.comp measurable_prodMk_left).const_mul _
    rw [lintegral_add_right _ m1, lintegral_add_left ms, lintegral_indicator_one mb,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum _ fun h _ => (mk h).const_mul _, ENNReal.ofReal_add (div_nonneg U0 (by linarith)) z0]
    refine add_le_add_left (add_le_add ?_ (hz d)) _
    refine (mul_le_mul_right (sum_le_sum fun h _ => (lintegral_const_mul _ (mk h)).trans_le
      (mul_le_mul_right (mean d h) _)) _).trans_eq ?_
    rw [← sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, ω1, ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul (one_div_nonneg.2 (by linarith)), one_div_mul_eq_div]
  have all : S.pass ≤ ENNReal.ofReal (U / (1 - x) + rare k T n w ς θ) + ENNReal.ofReal x * S.pass := by
    refine (pass_dens (ψ := ψ) (v := v) hS).trans_le ((lintegral_mono at_d).trans ?_)
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine add_le_add_right ((mul_le_mul_right he _).trans_eq ?_) _
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine congrArg (ENNReal.ofReal · * _) ?_
    change _ * (2 * (gap k T (factor v) w ς θ * ε)) = _
    have : x ^ 2 = (1 + √(weightSq K v)) ^ 2 * (gap k T (factor v) w ς θ * ε) := by
      simp only [x]; rw [mul_pow, sq_sqrt (by positivity)]
    field_simp
    linarith
  have fin : S.pass ≠ ∞ := by
    rw [pass_dens (ψ := ψ) (v := v) hS]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono (g := fun _ => 1) fun d =>
      (lintegral_mono (g := fun _ => 1) (mass_le hS d)).trans (by simp)).trans (by simp))
  have I0 : 0 ≤ U / (1 - x) + rare k T n w ς θ := add_nonneg (div_nonneg U0 (by linarith)) z0
  rw [← ENNReal.ofReal_toReal fin] at all ⊢
  rw [← ENNReal.ofReal_mul x0.le, ← ENNReal.ofReal_add I0 (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at all
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (by linarith)]
  linarith

end LowerBounds.Reject.Rests
