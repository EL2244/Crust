import LowerBounds.Reject.Rests.Proof.Cells
import LowerBounds.Reject.Rests.Proof.Roots
import LowerBounds.Reject.Masked.Proof.FinalBasic
/-! # Off a rare set of hidden values, single pieces move the density little -/
noncomputable section
namespace LowerBounds.Reject.Rests
open MeasureTheory ProbabilityTheory Real Finset Submodule
open LowerBounds.Reject.Masked
open LowerBounds.Reject.Gauss (hell)
open scoped ENNReal NNReal InnerProductSpace

variable {T R n M m k : ℕ} {D ι κ : Type} [MeasurableSpace D] [Fintype ι] [Fintype κ]
  {S : Model T R n M D} {ψ v : Fin T → Fin M → ℝ} {dir : D → ι → Matrix (Fin n) (Fin n) ℝ}
  {C : D → κ → Matrix (Fin m) (Fin n) ℝ} {f t τ ε w θ : ℝ} {kind : Kind}

theorem measurable_moves (hS : S.Ok τ) (h : Fin T) : Measurable fun p : D × Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n)) =>
    moved (rows _ {h}) fun z => √((fr S ψ v).dens p.1 z p.2) :=
  TurnGap.measurable_moved (U := fun _ => rows _ {h}) (by fun_prop)
    (ErrorLate.meas_dens hS measurable_fst.fst measurable_snd measurable_fst.snd).sqrt

/-- One signer at fixed data. -/
theorem energy_at (hS : S.Ok τ) (hc : Cells S v dir C k f t) (h : Fin T) (d : D) {L : Submodule ℝ (Euc (Fin M ⊕ Fin T))}
    {G : Set (Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n)))} (hG : MeasurableSet G)
    (hi : ∀ g y, mix (tens _ L) g y ∈ G ↔ g ∈ G) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hg : ∀ g ∈ G, ∀ x, lam * ‖(rows _ {h}).starProjection x‖ ^ 2 ≤
      ∫ ω, ‖(rows _ {h} ⊓ (read S v dir h d (mix (tens _ L) g ω))ᗮ).starProjection x‖ ^ 2 ∂normal _) :
    ENNReal.ofReal lam * ∫⁻ g, G.indicator (fun g => moved (rows _ {h}) fun z => √((fr S ψ v).dens d z g)) g ∂normal _ ≤
      ∫⁻ z, ∫⁻ g, ∫⁻ y, ENNReal.ofReal (hell ((fr S ψ v).dens d z g) ((fr S ψ v).dens d z (mix (tens _ L) g y)))
        ∂normal _ ∂normal _ ∂normal _ := by
  set U := tens (Fin R × Fin n) L
  have m1 : Measurable fun g => moved (rows _ {h}) fun z => √((fr S ψ v).dens d z g) := by
    have := (measurable_moves (ψ := ψ) (v := v) hS h).comp (measurable_prodMk_left (x := d)); exact this
  have m2 : Measurable fun q : Euc (Fin T × (Fin R × Fin n)) × Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n)) ×
      Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n)) =>
      ENNReal.ofReal (hell ((fr S ψ v).dens d q.1 q.2.1) ((fr S ψ v).dens d q.1 (mix U q.2.1 q.2.2))) :=
    ErrorEarly.measurable_hell (ErrorLate.meas_dens hS measurable_const measurable_fst measurable_snd.fst)
      (ErrorLate.meas_dens hS measurable_const measurable_fst ((measurable_mix U).comp measurable_snd))
  have m3 : Measurable fun g => ∫⁻ y, ∫⁻ z,
      ENNReal.ofReal (hell ((fr S ψ v).dens d z g) ((fr S ψ v).dens d z (mix U g y))) ∂normal _ ∂normal _ :=
    (m2.comp (measurable_snd.prodMk measurable_fst)).lintegral_prod_right'.lintegral_prod_right'
  rw [ErrorEarly.swap_in _ _ _ _ m2, ← Early.lintegral_mix U m3, ← Early.lintegral_mix U (m1.indicator hG),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun g => ?_
  by_cases hgG : g ∈ G
  swap
  · simp [Set.indicator_of_notMem (mt (hi g _).1 hgG)]
  simp only [Set.indicator_of_mem ((hi g _).2 hgG), Early.mix_mix]
  have mx : Measurable (mix U g) := (measurable_mix U).comp measurable_prodMk_left
  refine turn_holds _ _ (normal _) (rows _ {h}) (fun ω => rows _ {h} ⊓ (read S v dir h d (mix U g ω))ᗮ)
    (fun ω z => √((fr S ψ v).dens d z (mix U g ω))) lam h0 h1 (fun _ => inf_le_left) ?_
    (ErrorLate.meas_dens hS measurable_const measurable_snd (mx.comp measurable_fst)).sqrt
    (fun ω => by simpa only [sq_sqrt (dens_nonneg _ _ _)] using mass_le hS d _) (fun ω x y => ?_) (hg g hgG)
  · simp only [proj_inf (read_le h d _)]
    have me : ∀ i, Measurable fun ω => emb h (lin (scale S) (dir d i) (lift T (v h)) (mix U g ω)) := fun i => by
      have := (LinearMap.continuous_of_finiteDimensional (emb h)).measurable.comp
        ((lin (scale S) (dir d i) (lift T (v h))).measurable.comp mx)
      exact this
    have := measurable_span me univ
    exact Measurable.sub (by fun_prop) this
  · rw [← dens_still hc (ErrorEarly.mix_sub_mem _ x y) x, add_sub_cancel]

theorem energy_of (hI : InClass S ψ v kind τ ε w) (hc : Cells S v dir C k f t) (ht : 0 < t) (hf : 0 < f)
    (hk : k * (w * t / f) < 1) (hθ : 1 < θ) :
    ∃ good : Set (D × Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n))), MeasurableSet good ∧
      (∀ d, normal _ {g | (d, g) ∉ good} ≤
        ENNReal.ofReal (T * Fintype.card κ * exp (-(θ - 1 - log θ) / (2 * (w * t / f))))) ∧
      ∫⁻ d, ∫⁻ g, good.indicator (fun p => ∑ h, moved (rows _ {h}) fun z => √((fr S ψ v).dens p.1 z p.2)) (d, g)
        ∂normal _ ∂S.data ≤ ENNReal.ofReal (2 * ((1 - k * (w * t / f) + 2 * (w * t / f)) / (1 - k * (w * t / f)) ^ 2 * T *
          (1 + θ * (factor v - 1)) * ε)) * S.pass := by
  have he := early hI
  obtain ⟨hS, hT, hb, hr, -, hε, -, hw, -⟩ := hI
  have hτ := hS.2.2.2.2.2.1
  obtain ⟨hn, r₀, -⟩ := Final.exists_weight hb.ne'
  have hl := fun r => (scale_le hτ hb hw r).2
  have hs : 0 < ∑ r, scale S r ^ 2 := (mul_pos_iff_of_pos_right (mul_pos hn hτ)).1
    ((sum_scale S τ).symm ▸ mul_pos (by exact_mod_cast hT) hb)
  have w0 : 0 < w := by
    have := sum_le_sum fun r (_ : r ∈ univ) => hl r
    rw [sum_const, nsmul_eq_mul] at this
    exact (mul_pos_iff_of_pos_right hs).1 (not_le.1 fun h => (hs.trans_le this).not_ge (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h))
  set c := w * t / f with hcd
  have c0 : 0 < c := by positivity
  let p : Fin T → Euc (Fin M ⊕ Fin T) := fun h => (ℝ ∙ lift T (ψ h)).starProjection (lift T (v h))
  have hp : ∀ h, 1 ≤ ‖p h‖ ^ 2 ∧ ‖lift T (v h) - p h‖ ^ 2 = v h ⬝ᵥ v h - ‖p h‖ ^ 2 := fun h => by
    refine ⟨?_, ?_⟩
    · have e := (ℝ ∙ lift T (ψ h)).starProjection_inner_eq_zero (lift T (v h)) _ (mem_span_singleton_self _)
      rw [inner_sub_left, inner_lift, (hr h).2.2 h, if_pos rfl, sub_eq_zero] at e
      have := real_inner_mul_inner_self_le (p h) (lift T (ψ h))
      rw [← e, inner_lift, real_inner_self_eq_norm_sq] at this
      nlinarith [(hr h).2.1, sq_nonneg ‖p h‖]
    · rw [← norm_lift (T := T), (ℝ ∙ lift T (ψ h)).norm_sq_eq_add_norm_sq_starProjection (lift T (v h)),
        starProjection_orthogonal_val]
      ring
  have hV : ∀ h, 1 ≤ v h ⬝ᵥ v h := fun h => by nlinarith [(hp h).1, (hp h).2, sq_nonneg ‖lift T (v h) - p h‖]
  let G : Fin T → Set (D × Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n))) := fun h => {x | ∀ j,
    ‖lin (scale S) (C x.1 j) (lift T (v h) - p h) x.2‖ ^ 2 ≤ θ * ((∑ r, scale S r ^ 2) * f * ‖lift T (v h) - p h‖ ^ 2)}
  have mG : ∀ h, MeasurableSet (G h) := fun h => by
    simp only [G, Set.ofPred_forall, EuclideanSpace.real_norm_sq_eq, lin_apply]
    refine MeasurableSet.iInter fun j => measurableSet_le (Finset.measurable_sum _ fun c _ => Measurable.pow_const
      (Measurable.const_mul (Finset.measurable_sum _ fun b _ => ((hc.meas j _ _).comp measurable_fst).mul ?_) _) _)
      measurable_const
    exact measurable_const.inner ((LinearMap.continuous_of_finiteDimensional _).measurable.comp measurable_snd)
  refine ⟨⋂ h, G h, MeasurableSet.iInter mG, fun d => ?_, ?_⟩
  · have e : {g | (d, g) ∉ ⋂ h, G h} = ⋃ q : Fin T × κ, {g | θ * frob (lin (scale S) (C d q.2) (lift T (v q.1) - p q.1)) <
        ‖lin (scale S) (C d q.2) (lift T (v q.1) - p q.1) g‖ ^ 2} := by
      ext g; simp [G, frob_lin, hc.size]
    rw [e]
    refine (measure_iUnion_fintype_le _ _).trans ((sum_le_sum fun q _ => chernoff_holds _ _ _ c θ c0 hθ fun y => ?_).trans_eq ?_)
    · refine (lin_le ht.le (hc.stretch d _) hl (by positivity) _ y).trans_eq ?_
      rw [frob_lin, hc.size, hcd]; field_simp
    · rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
        ← Nat.cast_mul, ENNReal.ofReal_natCast]
  have k0 : 0 ≤ k * c := by positivity
  set g₀ := (1 - k * c + 2 * c) / (1 - k * c) ^ 2 with hg₀
  have k1 : 0 < 1 - k * c := sub_pos.2 hk
  have g1 : 1 ≤ g₀ := by rw [hg₀, one_le_div (by positivity)]; nlinarith
  have r1 : ∀ h, 1 ≤ 1 + θ * (v h ⬝ᵥ v h - 1) := fun h => by nlinarith [hV h]
  have one : ∀ h, ∫⁻ d, ∫⁻ g, (G h).indicator (fun x => moved (rows _ {h}) fun z => √((fr S ψ v).dens x.1 z x.2)) (d, g)
      ∂normal _ ∂S.data ≤ ENNReal.ofReal (2 * (g₀ * (1 + θ * (v h ⬝ᵥ v h - 1)) * ε)) * S.pass := fun h => by
    have q1 : 1 ≤ g₀ * (1 + θ * (v h ⬝ᵥ v h - 1)) := one_le_mul_of_one_le_of_one_le g1 (r1 h)
    have := (lintegral_mono fun d => energy_at (ψ := ψ) hS hc h d (L := ℝ ∙ lift T (ψ h)) (G := Prod.mk d ⁻¹' G h)
      (measurable_prodMk_left (mG h)) (fun g y => by
        simp only [G, Set.mem_preimage, Set.mem_ofPred_eq, lin_mix, p,
          (starProjection_apply_eq_zero_iff _).2 (sub_starProjection_mem_orthogonal _), sub_zero,
          show ∀ j, lin (scale S) (C d j) 0 y = 0 from fun j => by simpa using lin_smul 0 0 y, add_zero])
      (lam := (g₀ * (1 + θ * (v h ⬝ᵥ v h - 1)))⁻¹) (by positivity) (inv_le_one_of_one_le₀ q1) fun g hg =>
        gap_at hc w0.le ht.le hf hs hl hk h d (one_pos.trans_le (hp h).1) (r := θ * (v h ⬝ᵥ v h - 1)) (fun j => (hg j).trans (by
          rw [frob_lin, hc.size, (hp h).2, mul_assoc θ, mul_left_comm (_ - 1)]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by linarith)
          nlinarith [(hp h).1, hV h])) (by rw [hg₀, ← hcd]; field_simp) (inv_le_one_of_one_le₀ q1)).trans (he h)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.inv_mul_le_iff (by simpa using one_pos.trans_le q1) ENNReal.ofReal_ne_top] at this
    refine this.trans_eq ?_
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul (zero_le_one.trans q1), ENNReal.ofReal_ofNat]; ring
  have mi := fun h => (measurable_moves (ψ := ψ) (v := v) hS h).indicator (mG h)
  refine (lintegral_mono fun d => lintegral_mono (g := fun g => ∑ h, (G h).indicator
    (fun x => moved (rows _ {h}) fun z => √((fr S ψ v).dens x.1 z x.2)) (d, g)) fun g => ?_).trans ?_
  · by_cases hg : (d, g) ∈ ⋂ h, G h
    · simp only [Set.indicator_of_mem hg, Set.indicator_of_mem (Set.mem_iInter.1 hg _), le_refl]
    · simp [Set.indicator_of_notMem hg]
  refine ((lintegral_congr fun d => lintegral_finsetSum univ fun h _ => (mi h).comp (measurable_prodMk_left (x := d))).trans
    (lintegral_finsetSum _ fun h _ => (mi h).lintegral_prod_right')).trans_le ((sum_le_sum fun h _ => one h).trans_eq ?_)
  rw [← sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun h _ => by have := r1 h; positivity]
  congr 2
  have : (T : ℝ) ≠ 0 := by positivity
  simp only [← mul_sum, ← sum_mul, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, factor]
  field_simp

end LowerBounds.Reject.Rests
