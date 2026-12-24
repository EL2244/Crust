import LowerBounds.Reject.Masked.Proof.ErrorEarlyMean
import LowerBounds.Reject.Masked.Proof.ErrorEarlyShift
/-! # The errors against the coalitions that miss one signer -/
noncomputable section
namespace LowerBounds.Reject.Masked
open MeasureTheory ProbabilityTheory Real Finset Function View
open LowerBounds.Reject.Gauss (Vec hell)
open scoped ENNReal NNReal InnerProductSpace

namespace ErrorEarly
variable {T R n M L : ℕ} {D ι : Type} [MeasurableSpace D] [Fintype ι] [DecidableEq ι] {S : Model T R n M D}
  {X : Chain T M L ι} {Ξ : Fin T → Euc (Fin M ⊕ ι)} {τ : ℝ}

/-- The outer integral moves inside. -/
theorem swap_in {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] (μ : Measure A) (ν : Measure B)
    (ρ : Measure C) [SFinite μ] [SFinite ν] [SFinite ρ] (f : A → B → C → ℝ≥0∞)
    (hf : Measurable fun q : A × B × C => f q.1 q.2.1 q.2.2) :
    ∫⁻ a, ∫⁻ b, ∫⁻ c, f a b c ∂ρ ∂ν ∂μ = ∫⁻ b, ∫⁻ c, ∫⁻ a, f a b c ∂μ ∂ρ ∂ν := by
  have h1 : Measurable fun q : (A × B) × C => f q.1.1 q.1.2 q.2 :=
    hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  rw [lintegral_lintegral_swap (f := fun a b => ∫⁻ c, f a b c ∂ρ) h1.lintegral_prod_right'.aemeasurable]
  exact lintegral_congr fun b => lintegral_lintegral_swap (f := fun a c => f a b c)
    (hf.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aemeasurable

theorem pass_eq (hS : S.Ok τ) : (frame S X Ξ).pass = S.pass := by
  refine lintegral_congr fun d => ?_
  have hm : Measurable fun p : (Fin M → Vec R n) × (Fin T → Vec R n) => (S.acc d p.1 p.2 : ℝ≥0∞) :=
    meas_acc hS measurable_const measurable_fst measurable_snd
  rw [← (S.preserving_hiddenOf (ι := ι)).lintegral_comp hm.lintegral_prod_right']
  exact lintegral_congr fun g => S.preserving_piecesOf.lintegral_comp
    (f := fun y => (S.acc d (S.hiddenOf g) y : ℝ≥0∞)) (meas_acc hS measurable_const measurable_const measurable_id)

theorem inner_first (hX : X.Ok S.key) (hΞ : X.Shift Ξ) (h i : Fin T) :
    ⟪Ξ i, X.padded (X.first h)⟫_ℝ = if h = i then 1 else 0 := by
  have h0 : X.level (X.first h) = 0 := (hX.2.2.2.2 _).2 ⟨h, rfl⟩
  have := Chain.shift_inner hX hΞ (J := X.first h) (u := EuclideanSpace.single i 1)
    (by rw [h0, Chain.flat_zero hX]; trivial) (i := h) (by rw [hX.2.2.2.1]; exact mem_singleton_self h)
  rw [real_inner_comm]
  simpa [ite_smul] using this

omit [Fintype ι] in
theorem hidden_move {J : ι} {g g' : Euc ((Fin M ⊕ ι) × (Fin R × Fin n))} {t : Fin R × Fin n → ℝ}
    (ht : ∀ c, t c • X.padded J = slice c (g' - g)) (k : Fin M) (c : Fin R × Fin n) :
    S.hiddenOf g' k c = S.hiddenOf g k c + X.lack J k * (S.spread c.1 * t c) := by
  have : t c * X.lack J k = g' (Sum.inl k, c) - g (Sum.inl k, c) := congrArg (fun v => v (Sum.inl k)) (ht c)
  simp only [Model.hiddenOf]
  linear_combination (-S.spread c.1) * this

theorem comb_move {E E' : Fin M → Vec R n} {ψ : Fin M → ℝ} {t : Vec R n} (h : ∀ k c, E' k c = E k c + ψ k * t c)
    (a : Fin M → ℝ) (c : Fin R × Fin n) : comb E' a c = comb E a c + (a ⬝ᵥ ψ) * t c := by
  simp only [comb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h, mul_add, sum_add_distrib, dotProduct, sum_mul, mul_assoc]

theorem off_move {E E' : Fin M → Vec R n} {ψ : Fin M → ℝ} {t : Vec R n} (h : ∀ k c, E' k c = E k c + ψ k * t c)
    (hψ : ψ ⬝ᵥ ψ ≠ 0) : off ψ E' = off ψ E := by
  ext k c
  simp only [off, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, comb_move h, h]
  field_simp
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem lack_ne (hX : X.Ok S.key) (J : ι) : X.lack J ⬝ᵥ X.lack J ≠ 0 := fun h0 => by
  have := (hX.1 J).2.2.1
  rw [dotProduct_self_eq_zero.1 h0, dotProduct_zero] at this
  exact zero_ne_one this

omit [Fintype ι] in
theorem exists_move {J : ι} {x : Euc ((Fin M ⊕ ι) × (Fin R × Fin n))} (hx : x ∈ tens _ (ℝ ∙ X.padded J)) :
    ∃ t : Fin R × Fin n → ℝ, ∀ c, t c • X.padded J = slice c x := by
  choose t ht using fun c => Submodule.mem_span_singleton.1 (mem_tens.1 hx c)
  exact ⟨t, ht⟩

/-- The shifted pieces and the view lie at the same distance. -/
theorem sides (hS : S.Ok τ) (hX : X.Ok S.key) (hΞ : X.Shift Ξ) (h : Fin T) (d : D)
    {g g' : Euc ((Fin M ⊕ ι) × (Fin R × Fin n))} (hg : g' - g ∈ tens _ (ℝ ∙ X.padded (X.first h))) :
    ∫⁻ z, ENNReal.ofReal (hell ((frame S X Ξ).dens d z g) ((frame S X Ξ).dens d z g')) ∂normal _ =
      ∫⁻ x, ∫⁻ z, ENNReal.ofReal (hell (View.dens S {h} h d (S.hiddenOf g) x z).toReal
        (View.dens S {h} h d (S.hiddenOf g') x z).toReal) ∂volume ∂S.pieces := by
  obtain ⟨t, ht⟩ := exists_move hg
  have hT : (0 : ℝ) < T := by exact_mod_cast h.pos
  have ad : ∀ i c, ((frame S X Ξ).B d).adjoint (g' - g) (i, c) =
      S.spread c.1 * √T / S.width c.1 * ∑ b, S.chal d c.2 b * (t (c.1, b) * if h = i then 1 else 0) := fun i c => by
    rw [adjoint_B]
    simp only [← ht, real_inner_smul_right, inner_first hX hΞ]
  have hs : ((frame S X Ξ).B d).adjoint g' = ((frame S X Ξ).B d).adjoint g + ((frame S X Ξ).B d).adjoint (g' - g) := by
    rw [map_sub, add_sub_cancel]
  rw [view_side hS h d (δ := fun c => S.width c.1 / √T * ((frame S X Ξ).B d).adjoint (g' - g) (h, c)) fun w => ?_,
    ← shift_side hS h d _ _ (((frame S X Ξ).B d).adjoint g) _ fun i c hi => by rw [ad]; simp [hi.symm], ← hs]
  · simp only [Frame.dens, ratio_eq]
    rfl
  ext c
  have hw := (hS.2.2.2.2.1 c.1).ne'
  have hr : √(T : ℝ) ≠ 0 := (sqrt_pos.2 hT).ne'
  simp only [Model.shown, Pi.add_apply, comb_move (hidden_move (S := S) ht), (hX.1 _).2.2.1, ad, if_true, mul_one, one_mul,
    mul_add, sum_add_distrib, add_assoc, mul_sum]
  congr 2
  exact sum_congr rfl fun b _ => by field_simp

/-- The error of resampling at fixed data. -/
theorem at_data (hS : S.Ok τ) (hX : X.Ok S.key) (hΞ : X.Shift Ξ) (h : Fin T)
    {G : D × (Fin M → Vec R n) × (Fin T → Vec R n) × Vec R n → ℝ} (hG : Measurable G) (d : D) :
    ∫⁻ z, ∫⁻ g, ∫⁻ y, ENNReal.ofReal (hell ((frame S X Ξ).dens d z g)
      ((frame S X Ξ).dens d z (mix (tens _ (ℝ ∙ X.padded (X.first h))) g y))) ∂normal _ ∂normal _ ∂normal _ ≤
      2 * ∫⁻ x, ∫⁻ E, ∫⁻ z, ENNReal.ofReal (hell (View.dens S {h} h d E x z).toReal (G (d, off (X.lack (X.first h)) E, x, z)))
        ∂volume ∂S.hidden ∂S.pieces := by
  set U : Submodule ℝ (Euc ((Fin M ⊕ ι) × (Fin R × Fin n))) := tens _ (ℝ ∙ X.padded (X.first h)) with hU
  have hH := (S.preserving_hiddenOf (ι := ι)).measurable
  have hd : Measurable fun p : Euc (Fin T × (Fin R × Fin n)) × Euc ((Fin M ⊕ ι) × (Fin R × Fin n)) =>
      (frame S X Ξ).dens d p.1 p.2 := by
    refine Measurable.mul (hS.2.2.1.comp (measurable_const.prodMk ((hH.comp measurable_snd).prodMk
      (S.preserving_piecesOf.measurable.comp (by fun_prop))))).coe_nnreal_real ?_
    unfold ratio
    fun_prop
  have hm : Measurable fun q : Euc (Fin T × (Fin R × Fin n)) ×
      (Euc ((Fin M ⊕ ι) × (Fin R × Fin n)) × Euc ((Fin M ⊕ ι) × (Fin R × Fin n))) =>
      ENNReal.ofReal (hell ((frame S X Ξ).dens d q.1 q.2.1) ((frame S X Ξ).dens d q.1 (mix U q.2.1 q.2.2))) :=
    measurable_hell (hd.comp (measurable_fst.prodMk measurable_snd.fst))
      (hd.comp (measurable_fst.prodMk ((measurable_mix U).comp measurable_snd)))
  have hv : ∀ {Y : Type} [MeasurableSpace Y] {E : Y → Fin M → Vec R n} {x : Y → Fin T → Vec R n} {z : Y → Vec R n},
      Measurable E → Measurable x → Measurable z → Measurable fun q => (View.dens S {h} h d (E q) (x q) (z q)).toReal :=
    fun hE hx hz => (meas_dens hS {h} h measurable_const hE hx hz).ennreal_toReal
  have hg : ∀ {Y : Type} [MeasurableSpace Y] {E : Y → Fin M → Vec R n} {x : Y → Fin T → Vec R n} {z : Y → Vec R n},
      Measurable E → Measurable x → Measurable z → Measurable fun q => G (d, off (X.lack (X.first h)) (E q), x q, z q) :=
    fun hE hx hz => hG.comp (measurable_const.prodMk (((measurable_off _).comp hE).prodMk (hx.prodMk hz)))
  have key := resample (S.pieces.prod volume) U
    (a := fun ω g => √(View.dens S {h} h d (S.hiddenOf g) ω.1 ω.2).toReal)
    (c := fun ω g => √(G (d, off (X.lack (X.first h)) (S.hiddenOf g), ω.1, ω.2)))
    (hv (hH.comp measurable_snd) measurable_fst.fst measurable_fst.snd).sqrt
    (hg (hH.comp measurable_snd) measurable_fst.fst measurable_fst.snd).sqrt (C := √(ENNReal.ofReal (top S)).toReal)
    (fun ω g => by
      rw [abs_of_nonneg (sqrt_nonneg _)]
      exact sqrt_le_sqrt (ENNReal.toReal_mono ENNReal.ofReal_ne_top (dens_le_top hS _ _ _ _ _ _)))
    (fun ω g y => by
      obtain ⟨t, ht⟩ := exists_move (mix_sub_mem U g y)
      rw [off_move (hidden_move (S := S) ht) (lack_ne hX _)])
  refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
  · rw [swap_in _ _ _ _ hm]
    refine lintegral_congr fun g => lintegral_congr fun y => ?_
    rw [sides hS hX hΞ h d (mix_sub_mem U g y)]
    exact (lintegral_prod _ (measurable_hell (hv measurable_const measurable_fst measurable_snd)
      (hv measurable_const measurable_fst measurable_snd)).aemeasurable).symm
  have hf : ∀ {Y : Type} [MeasurableSpace Y] {E : Y → Fin M → Vec R n} {x : Y → Fin T → Vec R n} {z : Y → Vec R n},
      Measurable E → Measurable x → Measurable z → Measurable fun q => ENNReal.ofReal
        (hell (View.dens S {h} h d (E q) (x q) (z q)).toReal (G (d, off (X.lack (X.first h)) (E q), x q, z q))) :=
    fun hE hx hz => measurable_hell (hv hE hx hz) (hg hE hx hz)
  congr 1
  refine (lintegral_prod _ (Measurable.lintegral_prod_right'
    (hf (hH.comp measurable_snd) measurable_fst.fst measurable_fst.snd)).aemeasurable).trans (lintegral_congr fun x => ?_)
  rw [lintegral_lintegral_swap (μ := S.hidden) (hf measurable_fst (measurable_const (a := x)) measurable_snd).aemeasurable]
  exact lintegral_congr fun z => S.preserving_hiddenOf.lintegral_comp
    (hf measurable_id (measurable_const (a := x)) (measurable_const (a := z)))

end ErrorEarly
open ErrorEarly

theorem frameEarly_holds : FrameEarly := by
  intro T R n M L D ι _ _ _ S X Ξ τ ε lam hS hX hΞ hl hgap hk
  refine ⟨fun h g hg => mem_tens.2 fun c => ?_, fun x => ?_, fun h => ?_⟩
  · rw [Chain.fresh_zero hX]
    exact Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_range_self (f := fun h => X.padded (X.first h)) h)) (mem_tens.1 hg c)
  · simp only [frame, norm_sq_slices, slice_proj, Chain.fresh_zero hX]
    rw [mul_sum, sum_comm]
    exact sum_le_sum fun c _ => frame_le _ hl hgap _
  obtain ⟨G, hG, he⟩ := hk (X.first h)
  rw [hX.2.2.2.1, simError_eq hS (mem_singleton_self h)] at he
  rw [pass_eq hS]
  refine (lintegral_mono fun d => at_data hS hX hΞ h hG d).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  exact mul_le_mul_right he _

end LowerBounds.Reject.Masked
