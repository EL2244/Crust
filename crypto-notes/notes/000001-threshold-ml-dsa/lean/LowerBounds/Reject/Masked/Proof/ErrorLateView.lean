import LowerBounds.Reject.Masked.Proof.ErrorLateSeen
/-! # Means on views and means on shifted pieces -/
noncomputable section
namespace LowerBounds.Reject.Masked
open MeasureTheory Real Finset Function
open LowerBounds.Reject.Gauss (Vec hell)
open scoped ENNReal InnerProductSpace

namespace ErrorLate

theorem mix_mix {α : Type} [Fintype α] (U : Submodule ℝ (Euc α)) (g y y' : Euc α) : mix U (mix U g y) y' = mix U g y' := by
  have h : ∀ x, U.starProjection (U.starProjection x) = U.starProjection x := fun x =>
    Submodule.starProjection_eq_self_iff.2 (U.starProjection_apply_mem x)
  unfold mix
  rw [U.starProjection.map_add, U.starProjection.map_sub, h, h]
  abel

theorem sub_mix_mem {α : Type} [Fintype α] (U : Submodule ℝ (Euc α)) (g y : Euc α) : g - mix U g y ∈ U := by
  have : g - mix U g y = U.starProjection g - U.starProjection y := by unfold mix; abel
  exact this ▸ U.sub_mem (U.starProjection_apply_mem g) (U.starProjection_apply_mem y)

theorem lintegral_three {D P A : Type} [MeasurableSpace D] [MeasurableSpace P] [MeasurableSpace A] (μ : Measure D)
    (ν : Measure P) (γ : Measure A) [SFinite μ] [SFinite ν] [SFinite γ] {k : (D × P) × A → ℝ≥0∞} (hk : Measurable k) :
    ∫⁻ ω, k ω ∂(μ.prod ν).prod γ = ∫⁻ d, ∫⁻ g, ∫⁻ p, k ((d, p), g) ∂ν ∂γ ∂μ := by
  rw [lintegral_prod _ hk.aemeasurable, lintegral_prod _ hk.lintegral_prod_right'.aemeasurable]
  exact lintegral_congr fun d => lintegral_lintegral_swap (f := fun p g => k ((d, p), g))
    (hk.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable

variable {T R n M L : ℕ} {D ι : Type} [MeasurableSpace D] [Fintype ι] [DecidableEq ι]
  {S : Model T R n M D} {X : Chain T M L ι} {Ξ : Fin T → Euc (Fin M ⊕ ι)} {τ : ℝ}

section
variable {Z : Type} [MeasurableSpace Z] {d : Z → D} {x : Z → Fin T → Vec R n} {w : Z → Vec R n}
  {g : Z → Euc ((Fin M ⊕ ι) × (Fin R × Fin n))} {z : Z → Euc (Fin T × (Fin R × Fin n))}

theorem meas_seen (hS : S.Ok τ) (A : Finset (Fin T)) (i : Fin T) (hd : Measurable d) (hx : Measurable x) (hw : Measurable w)
    (hg : Measurable g) : Measurable fun ω => seen S X Ξ A i (d ω) (x ω) (w ω) (g ω) := by
  have := (measurable_seen (X := X) (Ξ := Ξ) hS.2.1 A i).comp ((hd.prodMk (hx.prodMk hw)).prodMk hg)
  exact this

theorem meas_view (hS : S.Ok τ) (A : Finset (Fin T)) (i : Fin T) (hd : Measurable d) (hx : Measurable x) (hw : Measurable w)
    (hg : Measurable g) : Measurable fun ω => View.dens S A i (d ω) (S.hiddenOf (g ω)) (x ω) (w ω) := by
  have := (View.measurable_dens hS A i).comp (hd.prodMk ((S.preserving_hiddenOf.measurable.comp hg).prodMk (hx.prodMk hw)))
  exact this

theorem meas_ratio (hS : S.Ok τ) (hd : Measurable d) (hz : Measurable z) (hg : Measurable g) :
    Measurable fun ω => ratio ((frame S X Ξ).B (d ω)) (z ω) (g ω) := by
  have a1 := (measurable_B S X Ξ hS.2.1).1.comp (hd.prodMk hz)
  have a2 := (measurable_B S X Ξ hS.2.1).2.comp (hd.prodMk hg)
  have := ((a1.inner (𝕜 := ℝ) hg).sub ((a2.norm.pow_const 2).div_const 2)).exp
  exact this

theorem meas_dens (hS : S.Ok τ) (hd : Measurable d) (hz : Measurable z) (hg : Measurable g) :
    Measurable fun ω => (frame S X Ξ).dens (d ω) (z ω) (g ω) := by
  have a2 := (measurable_B S X Ξ hS.2.1).2.comp (hd.prodMk hg)
  have := (hS.2.2.1.comp (hd.prodMk ((S.preserving_hiddenOf.measurable.comp hg).prodMk
    (S.preserving_piecesOf.measurable.comp (hz.sub a2))))).coe_nnreal_real.mul (meas_ratio (X := X) (Ξ := Ξ) hS hd hz hg)
  exact this

end

/-- What a simulation reads of the hidden vectors does not move along the direction that the coalition lacks. -/
theorem off_still (hX : X.Ok S.key) {J : ι} {g g' : Euc ((Fin M ⊕ ι) × (Fin R × Fin n))}
    (hg : g - g' ∈ (frame S X Ξ).U J) : off (X.lack J) (S.hiddenOf g) = off (X.lack J) (S.hiddenOf g') := by
  have h0 : X.lack J ⬝ᵥ X.lack J ≠ 0 := fun h => by
    have := (hX.1 J).2.2.1
    rw [dotProduct_self_eq_zero.1 h, dotProduct_zero] at this
    exact zero_ne_one this
  ext k c
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (mem_tens.1 hg c)
  have e : ∀ m, g (Sum.inl m, c) = g' (Sum.inl m, c) + t * X.lack J m := fun m => by
    have := congrArg (fun v : Euc (Fin M ⊕ ι) => v (Sum.inl m)) ht
    simp only [PiLp.smul_apply, smul_eq_mul, slice_apply, PiLp.sub_apply, Chain.padded, Sum.elim_inl] at this
    linarith
  have e2 : ∑ m, X.lack J m * (S.spread c.1 * (g' (Sum.inl m, c) + t * X.lack J m)) =
      ∑ m, X.lack J m * (S.spread c.1 * g' (Sum.inl m, c)) + S.spread c.1 * t * (X.lack J ⬝ᵥ X.lack J) := by
    rw [dotProduct, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun m _ => by ring
  simp only [off, comb, Model.hiddenOf, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, e, e2]
  field_simp
  ring

/-- A function of the sums over blocks has the same mean on views as on shifted pieces. -/
theorem view_eq (hS : S.Ok τ) (hX : X.Ok S.key) (hΞ : X.Shift Ξ) {J : ι} {i : Fin T} (hi : i ∈ X.miss J) (d : D)
    {g g' : Euc ((Fin M ⊕ ι) × (Fin R × Fin n))} (hg : g - g' ∈ (frame S X Ξ).U J)
    {k : Euc (Fin T × (Fin R × Fin n)) → ℝ≥0∞} (hk : Measurable k)
    (hV : ∀ z z', z - z' ∈ ((frame S X Ξ).V (X.level J))ᗮ → k z = k z') :
    ∫⁻ p, View.dens S (X.miss J) i d (S.hiddenOf g') p.1 p.2 * k (seen S X Ξ (X.miss J) i d p.1 p.2 g)
      ∂S.pieces.prod volume = ∫⁻ z, ENNReal.ofReal ((frame S X Ξ).dens d z g') * k z ∂normal _ := by
  have ms : Measurable fun p : (Fin T → Vec R n) × Vec R n => seen S X Ξ (X.miss J) i d p.1 p.2 g :=
    meas_seen hS _ i measurable_const measurable_fst measurable_snd measurable_const
  have md : Measurable fun p : (Fin T → Vec R n) × Vec R n => View.dens S (X.miss J) i d (S.hiddenOf g') p.1 p.2 :=
    meas_view hS _ i measurable_const measurable_fst measurable_snd measurable_const
  have ma : Measurable fun w => (S.acc d (S.hiddenOf g') w : ℝ≥0∞) :=
    (hS.2.2.1.comp (measurable_const.prodMk measurable_prodMk_left)).coe_nnreal_ennreal
  have msh : Measurable fun w => S.shown d (S.hiddenOf g') w := by
    have := (View.measurable_shown (S := S) hS.2.1).comp (measurable_const (a := d).prodMk
      (measurable_prodMk_left (x := S.hiddenOf g')))
    exact this
  have mw : Measurable fun w => (S.acc d (S.hiddenOf g') w : ℝ≥0∞) *
      k (seen S X Ξ (X.miss J) i d w (S.shown d (S.hiddenOf g') w) g) :=
    ma.mul (hk.comp (meas_seen hS _ i measurable_const measurable_id msh measurable_const))
  obtain ⟨v, hv⟩ : ∃ v, v = ((frame S X Ξ).B d).adjoint g' := ⟨_, rfl⟩
  have mz : Measurable fun z => (S.acc d (S.hiddenOf g') (S.piecesOf (z - v)) : ℝ≥0∞) * k z :=
    (ma.comp (S.preserving_piecesOf.measurable.comp (measurable_id.sub_const _))).mul hk
  have e1 : ∀ x, ∫⁻ z, View.dens S (X.miss J) i d (S.hiddenOf g') x z * k (seen S X Ξ (X.miss J) i d x z g) =
      ∫⁻ y, S.acc d (S.hiddenOf g') ((X.miss J).piecewise y x) * k (seen S X Ξ (X.miss J) i d ((X.miss J).piecewise y x)
        (S.shown d (S.hiddenOf g') ((X.miss J).piecewise y x)) g) ∂S.pieces := fun x => by
    simp only [seen_piecewise]
    exact View.lintegral_dens hS hi d _ x (φ := fun z => k (seen S X Ξ (X.miss J) i d x z g))
      (hk.comp (meas_seen hS _ i measurable_const measurable_const measurable_id measurable_const))
  have e2 : ∀ y, (S.acc d (S.hiddenOf g') (S.piecesOf y) : ℝ≥0∞) *
      k (seen S X Ξ (X.miss J) i d (S.piecesOf y) (S.shown d (S.hiddenOf g') (S.piecesOf y)) g) =
      S.acc d (S.hiddenOf g') (S.piecesOf (y + v - v)) * k (y + v) := fun y => by
    rw [hV _ _ (seen_true hS.2.2.2.2.1 hX hΞ hi d y hg), add_sub_cancel_right, hv]
  have e3 : ∀ z, ENNReal.ofReal (exp (⟪v, z⟫_ℝ - ‖v‖ ^ 2 / 2)) * (S.acc d (S.hiddenOf g') (S.piecesOf (z - v)) * k z) =
      ENNReal.ofReal ((frame S X Ξ).dens d z g') * k z := fun z => by
    rw [Frame.dens, ratio, real_inner_comm, ← ContinuousLinearMap.adjoint_inner_right, ← hv, ← mul_assoc,
      mul_comm (ENNReal.ofReal _), ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    rfl
  have mp : Measurable fun p : (Fin T → Vec R n) × Vec R n =>
      View.dens S (X.miss J) i d (S.hiddenOf g') p.1 p.2 * k (seen S X Ξ (X.miss J) i d p.1 p.2 g) := md.mul (hk.comp ms)
  rw [lintegral_prod _ mp.aemeasurable]
  simp only [e1]
  rw [View.lintegral_piecewise S _ mw, ← S.preserving_piecesOf.lintegral_comp mw]
  simp only [e2]
  rw [lintegral_shift v mz]
  simp only [e3]

theorem dens_le (hS : S.Ok τ) (d : D) (z : Euc (Fin T × (Fin R × Fin n))) (g : Euc ((Fin M ⊕ ι) × (Fin R × Fin n))) :
    (frame S X Ξ).dens d z g ≤ ratio ((frame S X Ξ).B d) z g :=
  mul_le_of_le_one_left (exp_pos _).le (NNReal.coe_le_one.2 (hS.2.2.2.1 _ _ _))

end ErrorLate

end LowerBounds.Reject.Masked
