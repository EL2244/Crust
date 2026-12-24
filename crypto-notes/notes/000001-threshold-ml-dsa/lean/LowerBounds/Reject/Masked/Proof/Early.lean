import LowerBounds.Reject.Masked.Proof.EarlyFixed
/-! # The first level -/
noncomputable section
namespace LowerBounds.Reject.Masked
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Gauss (hell)
open scoped ENNReal InnerProductSpace

namespace Early
variable {α β ι D : Type} {T L : ℕ} [Fintype α] [Fintype β] [MeasurableSpace D] {F : Frame α β ι D T L}
  {θ Γ : Fin (L + 1) → ℝ} {b2 l j : ℝ}

theorem dens_nonneg (d : D) (z : Euc β) (g : Euc α) : 0 ≤ F.dens d z g := mul_nonneg (NNReal.coe_nonneg _) (exp_pos _).le

theorem dens_le (h : F.Sound θ Γ b2 l j) (d : D) (z : Euc β) (g : Euc α) : F.dens d z g ≤ exp ⟪F.B d z, g⟫_ℝ :=
  (mul_le_of_le_one_left (exp_pos _).le (by exact_mod_cast h.2.2.2.2.1 d _ _)).trans
    (exp_le_exp.2 (sub_le_self _ (by positivity)))

theorem measurable_dens (h : F.Sound θ Γ b2 l j) : Measurable fun p : (D × Euc β) × Euc α => F.dens p.1.1 p.1.2 p.2 := by
  have h1 : Measurable fun p : (D × Euc β) × Euc α => F.B p.1.1 p.1.2 := by
    have := h.2.1.comp (measurable_fst : Measurable (Prod.fst : (D × Euc β) × Euc α → _)); exact this
  have h2 : Measurable fun p : (D × Euc β) × Euc α => (F.B p.1.1).adjoint p.2 := by
    have := h.2.2.1.comp ((measurable_fst : Measurable (Prod.fst : (D × Euc β) × Euc α → _)).fst.prodMk measurable_snd); exact this
  have h3 : Measurable fun p : (D × Euc β) × Euc α => F.acc p.1.1 p.2 (p.1.2 - (F.B p.1.1).adjoint p.2) := by
    have := h.2.2.2.1.comp ((measurable_fst : Measurable (Prod.fst : (D × Euc β) × Euc α → _)).fst.prodMk
      (measurable_snd.prodMk (measurable_fst.snd.sub h2))); exact this
  unfold Frame.dens ratio
  exact h3.coe_nnreal_real.mul ((h1.inner measurable_snd).sub ((h2.norm.pow_const 2).div_const 2)).exp

theorem dens_finite (h : F.Sound θ Γ b2 l j) (d : D) (z : Euc β) :
    ∫⁻ g, ENNReal.ofReal (F.dens d z g) ∂normal α ≠ ∞ := by
  have e := lintegral_shift (F.B d z) (F := fun _ => ENNReal.ofReal (exp (‖F.B d z‖ ^ 2 / 2))) measurable_const
  refine ne_top_of_le_ne_top (e.symm.trans_ne (by simp)) (lintegral_mono fun g => ?_)
  beta_reduce
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, sub_add_cancel]
  exact ENNReal.ofReal_le_ofReal (dens_le h d z g)

theorem dir_mem (d : D) (z : Euc β) (r : Fin (L + 1)) : F.dir θ d z r ∈ F.P r :=
  Submodule.smul_mem _ _ ((F.P r).starProjection_apply_mem _)

theorem ae_dir (h : F.Sound θ Γ b2 l j) (hj : 0 < j) (h0 : 0 < θ 0) (d : D) :
    ∀ᵐ z ∂normal β, ‖F.dir θ d z 0‖ ^ 2 = θ 0 := by
  have fin := (h.2.2.2.2.2.2.2.2.2.2.2.2.2 d 0 h0).trans_lt ENNReal.ofReal_lt_top
  refine (ae_lt_top (by fun_prop) fin.ne).mono fun z hz => ?_
  have hz' : ‖F.score d 0 z‖ ≠ 0 := fun e => by
    simp [e, ENNReal.zero_rpow_of_neg (neg_neg_of_pos hj)] at hz
  rw [Frame.dir, norm_smul, norm_neg, norm_div, norm_norm, div_mul_cancel₀ _ hz', Real.norm_of_nonneg (sqrt_nonneg _),
    sq_sqrt h0.le]

theorem constant (h : F.Sound θ Γ b2 l j) {K c : ℝ} (hc : c = √2 * √(1 / tail K) ∨ θ 0 = 1 ∧ c = 1 + √(1 / tail K))
    (d : D) (z : Euc β) (g : Euc α) : √(tail ((K - ⟪∑ r with r ≠ 0, F.dir θ d z r, g⟫_ℝ) / √(θ 0))) +
      √(1 - tail ((K - ⟪∑ r with r ≠ 0, F.dir θ d z r, g⟫_ℝ) / √(θ 0))) ≤ c * √(tail K) := by
  have ht := tail_pos K
  have e : √(1 / tail K) * √(tail K) = 1 := by rw [← sqrt_mul (by positivity), one_div_mul_cancel ht.ne', sqrt_one]
  rcases hc with rfl | ⟨h1, rfl⟩
  · rw [mul_assoc, e, mul_one]
    generalize (K - _) / _ = t
    have a := sq_sqrt (tail_pos t).le
    have b := sq_sqrt (sub_nonneg.2 (tail_le_one t))
    exact le_sqrt_of_sq_le (by nlinarith [sq_nonneg (√(tail t) - √(1 - tail t))])
  · have hs : ∑ r with r ≠ 0, θ r = 0 := by
      have := h.2.2.2.2.2.2.2.2.1
      rw [← add_sum_erase _ _ (mem_univ 0), ← filter_ne'] at this
      linarith
    have hz : ∑ r with r ≠ 0, F.dir θ d z r = 0 := sum_eq_zero fun r hr => by
      rw [Frame.dir, (sum_eq_zero_iff_of_nonneg fun r _ => h.2.2.2.2.2.2.2.1 r).1 hs r hr]; simp
    rw [hz, inner_zero_left, h1, sqrt_one, sub_zero, div_one, add_mul, one_mul, e]
    exact add_le_add_right (sqrt_le_one.2 (by linarith)) _

end Early
open Early

theorem earlyStep_of (hgap : SweepGap) : EarlyStep := by
  intro α β ι D T L _ _ _ _ F θ Γ b2 l j ε K lam x c h hj hE hε hlam h0 hx hx1 hc
  have := h.1
  have ht := tail_pos K
  have md := measurable_dens h
  set err : Fin T → D → Euc β → ℝ≥0∞ := fun i d z => ∫⁻ g, ∫⁻ y,
    ENNReal.ofReal (hell (F.dens d z g) (F.dens d z (mix (F.U (F.first i)) g y))) ∂normal α ∂normal α with herr
  have me : ∀ i, Measurable fun p : D × Euc β => err i p.1 p.2 := fun i => by
    refine Measurable.lintegral_prod_right' (f := fun q : (D × Euc β) × Euc α => ∫⁻ y,
      ENNReal.ofReal (hell (F.dens q.1.1 q.1.2 q.2) (F.dens q.1.1 q.1.2 (mix (F.U (F.first i)) q.2 y))) ∂normal α) ?_
    refine Measurable.lintegral_prod_right' (f := fun q : ((D × Euc β) × Euc α) × Euc α =>
      ENNReal.ofReal (hell (F.dens q.1.1.1 q.1.1.2 q.1.2) (F.dens q.1.1.1 q.1.1.2 (mix (F.U (F.first i)) q.1.2 q.2)))) ?_
    have a1 := md.comp (measurable_fst : Measurable (Prod.fst : ((D × Euc β) × Euc α) × Euc α → _))
    have a2 := md.comp ((measurable_fst : Measurable (Prod.fst : ((D × Euc β) × Euc α) × Euc α → _)).fst.prodMk
      ((measurable_mix (F.U (F.first i))).comp (measurable_fst.snd.prodMk measurable_snd)))
    have a3 := ((a1.sqrt.sub a2.sqrt).pow_const 2).ennreal_ofReal
    exact a3
  have ms : Measurable fun p : D × Euc β => ENNReal.ofReal (c ^ 2 / (2 * x * lam)) * ∑ i, err i p.1 p.2 :=
    (Finset.measurable_sum _ fun i _ => me i).const_mul _
  have at_z : ∀ d, ∀ᵐ z ∂normal β,
      ∫⁻ g, ENNReal.ofReal (F.dens d z g * cut K (1 - θ 0) ⟪∑ r with r ≠ 0, F.dir θ d z r, g⟫_ℝ) ∂normal α ≤
      ENNReal.ofReal (1 / (1 - x)) *
        ∫⁻ g in {g | K < ⟪∑ r, F.dir θ d z r, g⟫_ℝ}, ENNReal.ofReal (exp ⟪F.B d z, g⟫_ℝ / tail K) ∂normal α +
        ENNReal.ofReal (c ^ 2 / (2 * x * lam)) * ∑ i, err i d z := fun d => (ae_dir h hj h0 d).mono fun z hz => by
    have m : Measurable (F.dens d z) := by
      have := md.comp (measurable_prodMk_left (x := (d, z))); exact this
    have hv' : ∑ r with r ≠ 0, F.dir θ d z r ∈ (F.P 0)ᗮ :=
      Submodule.sum_mem _ fun r hr => h.2.2.2.2.2.1 (mem_filter.1 hr).2 (dir_mem d z r)
    refine (fixed (dir_mem d z 0) hv' h0 hz m (dens_nonneg d z) (dens_finite h d z) hx hx1 (constant h hc d z)).trans
      (add_le_add (mul_le_mul_right ?_ _) ?_)
    · rw [filter_ne', add_sum_erase _ _ (mem_univ 0)]
      exact lintegral_mono fun g => ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (dens_le h d z g) ht.le)
    · have h2 : MemLp (fun g => √(F.dens d z g)) 2 (normal α) := by
        rw [memLp_two_iff_integrable_sq m.sqrt.aestronglyMeasurable]
        simp_rw [sq_sqrt (dens_nonneg d z _)]
        exact ⟨m.aestronglyMeasurable,
          (hasFiniteIntegral_iff_ofReal (ae_of_all _ (dens_nonneg d z))).2 (dens_finite h d z).lt_top⟩
      refine le_trans (le_of_eq ?_) (mul_le_mul_right (hgap α T _ _ lam _ hlam.le hE.1 hE.2.1 m.sqrt h2) _)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2; field_simp
  have total : ∫⁻ d, ∫⁻ z, ENNReal.ofReal (c ^ 2 / (2 * x * lam)) * ∑ i, err i d z ∂normal β ∂F.data ≤
      ENNReal.ofReal (c ^ 2 * T * ε / (lam * x)) * F.pass := by
    have e : ∀ d, ∫⁻ z, ∑ i, err i d z ∂normal β = ∑ i, ∫⁻ z, err i d z ∂normal β := fun d =>
      lintegral_finsetSum _ fun i _ => by have := (me i).comp (measurable_prodMk_left (x := d)); exact this
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, e]
    rw [lintegral_finsetSum _ fun i _ => (me i).lintegral_prod_right']
    refine (mul_le_mul_right (sum_le_sum fun i _ => hE.2.2 i) _).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat 2,
      ← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2; field_simp
  refine le_trans ?_ (add_le_add_right total _)
  rw [Frame.weighed, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_right _ ms.lintegral_prod_right']
  refine lintegral_mono fun d => ?_
  beta_reduce
  have ms' : Measurable fun z => ENNReal.ofReal (c ^ 2 / (2 * x * lam)) * ∑ i, err i d z := by
    have := ms.comp (measurable_prodMk_left (x := d)); exact this
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_right _ ms']
  exact lintegral_mono_ae (at_z d)

end LowerBounds.Reject.Masked
