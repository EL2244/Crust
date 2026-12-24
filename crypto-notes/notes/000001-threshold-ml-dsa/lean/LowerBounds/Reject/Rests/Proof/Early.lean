import LowerBounds.Reject.Rests.Proof.Lin
import LowerBounds.Reject.Masked.Proof.ErrorEarly
import LowerBounds.Reject.Masked.Proof.ErrorLateView
/-! # The errors against the coalitions that miss one signer, for pieces shifted by rests -/
noncomputable section
namespace LowerBounds.Reject.Rests
open MeasureTheory ProbabilityTheory Real Finset Function
open LowerBounds.Reject.Masked LowerBounds.Reject.Masked.View LowerBounds.Reject.Masked.ErrorEarly
open LowerBounds.Reject.Gauss (Vec hell)
open scoped ENNReal NNReal InnerProductSpace

namespace Seen
variable {T R n M L : ℕ} {D ι : Type} [MeasurableSpace D] [Fintype ι] [DecidableEq ι] {S : Model T R n M D}
  {X : Masked.Chain T M L ι} {Ξ : Fin T → Euc (Fin M ⊕ ι)} {τ : ℝ}

/-- The shifted pieces and the view lie at the same distance. -/
theorem sides (hS : S.Ok τ) (hX : X.Ok S.key) (hΞ : ∀ h i, ⟪Ξ i, X.padded (X.first h)⟫_ℝ = if h = i then 1 else 0) (h : Fin T) (d : D)
    {g g' : Euc ((Fin M ⊕ ι) × (Fin R × Fin n))} (hg : g' - g ∈ tens _ (ℝ ∙ X.padded (X.first h))) :
    ∫⁻ z, ENNReal.ofReal (hell ((frame S X Ξ).dens d z g) ((frame S X Ξ).dens d z g')) ∂normal _ =
      ∫⁻ x, ∫⁻ z, ENNReal.ofReal (hell (View.dens S {h} h d (S.hiddenOf g) x z).toReal
        (View.dens S {h} h d (S.hiddenOf g') x z).toReal) ∂volume ∂S.pieces := by
  obtain ⟨t, ht⟩ := exists_move hg
  have hT : (0 : ℝ) < T := by exact_mod_cast h.pos
  have ad : ∀ i c, ((frame S X Ξ).B d).adjoint (g' - g) (i, c) =
      S.spread c.1 * √T / S.width c.1 * ∑ b, S.chal d c.2 b * (t (c.1, b) * if h = i then 1 else 0) := fun i c => by
    rw [adjoint_B]
    simp only [← ht, real_inner_smul_right, hΞ]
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
theorem at_data (hS : S.Ok τ) (hX : X.Ok S.key) (hΞ : ∀ h i, ⟪Ξ i, X.padded (X.first h)⟫_ℝ = if h = i then 1 else 0) (h : Fin T)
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

end Seen

variable {T R n M : ℕ} {D : Type} [MeasurableSpace D] {S : Model T R n M D} {ψ v : Fin T → Fin M → ℝ} {k : Kind} {τ ε w : ℝ}

theorem early (hc : InClass S ψ v k τ ε w) (h : Fin T) :
    ∫⁻ d, ∫⁻ z, ∫⁻ g, ∫⁻ y, ENNReal.ofReal (hell ((fr S ψ v).dens d z g)
      ((fr S ψ v).dens d z (mix (tens _ (ℝ ∙ lift T (ψ h))) g y))) ∂normal _ ∂normal _ ∂normal _ ∂S.data ≤
      2 * (ENNReal.ofReal ε * S.pass) := by
  obtain ⟨hS, -, -, hr, -, -, hk, -⟩ := hc
  obtain ⟨G, hG, he⟩ := hk h
  rw [simError_eq hS (mem_singleton_self h)] at he
  have hX : (chain ψ).Ok S.key := ⟨fun J => by simp [chain, hr J], Fin.val_injective, fun _ _ _ _ _ h => h, fun _ => rfl,
    fun J => by simp [chain]⟩
  have := fun d => Seen.at_data (Ξ := fun h => lift T (v h)) hS hX
    (fun h i => by rw [padded_chain, inner_lift]; exact (hr i).2.2 h) h hG d
  rw [padded_chain] at this
  refine (lintegral_mono this).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  exact mul_le_mul_right he _

theorem dens_nonneg (d : D) (z : Euc (Fin T × (Fin R × Fin n))) (g : Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n))) :
    0 ≤ (fr S ψ v).dens d z g := mul_nonneg (NNReal.coe_nonneg _) (exp_pos _).le

theorem dens_le (hS : S.Ok τ) (d : D) (z : Euc (Fin T × (Fin R × Fin n))) (g : Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n))) :
    (fr S ψ v).dens d z g ≤ exp (⟪((fr S ψ v).B d).adjoint g, z⟫_ℝ - ‖((fr S ψ v).B d).adjoint g‖ ^ 2 / 2) :=
  (ErrorLate.dens_le hS d z g).trans_eq (ratio_eq _ _ _)

theorem mass_le (hS : S.Ok τ) (d : D) (g : Euc ((Fin M ⊕ Fin T) × (Fin R × Fin n))) :
    ∫⁻ z, ENNReal.ofReal ((fr S ψ v).dens d z g) ∂normal _ ≤ 1 := by
  have e := lintegral_shift (((fr S ψ v).B d).adjoint g) (F := fun _ => 1) measurable_const
  simp only [lintegral_const, measure_univ, mul_one] at e
  exact (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (dens_le hS d z g)).trans e.ge

/-- The chance of a pass is the mean of the density. -/
theorem pass_dens (hS : S.Ok τ) :
    S.pass = ∫⁻ d, ∫⁻ g, ∫⁻ z, ENNReal.ofReal ((fr S ψ v).dens d z g) ∂normal _ ∂normal _ ∂S.data := by
  rw [← pass_eq (X := chain ψ) (Ξ := fun h => lift T (v h)) hS]
  refine lintegral_congr fun d => lintegral_congr fun g => ?_
  have hm : Measurable fun z => ((fr S ψ v).acc d g (z - ((fr S ψ v).B d).adjoint g) : ℝ≥0∞) :=
    meas_acc hS measurable_const measurable_const (S.preserving_piecesOf.measurable.comp (measurable_id.sub_const _))
  have e := lintegral_shift (((fr S ψ v).B d).adjoint g) hm
  simp only [add_sub_cancel_right] at e
  refine e.trans (lintegral_congr fun z => ?_)
  rw [Frame.dens, ratio_eq, mul_comm, ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]

end LowerBounds.Reject.Rests
