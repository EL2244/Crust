import LowerBounds.Reject.Masked.Proof.LateBasic
/-! # The later levels: one function for each coalition and level -/
noncomputable section
namespace LowerBounds.Reject.Masked.Late
open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal InnerProductSpace

variable {α β ι D : Type} {T L : ℕ} [Fintype α] [Fintype β] [Fintype ι] [MeasurableSpace D] {F : Frame α β ι D T L}
  {θ Γ : Fin (L + 1) → ℝ} {b2 l j K ρ s : ℝ}

/-- The part of level `r`'s change of the weight that coalition `J` answers for. -/
def piece (F : Frame α β ι D T L) (θ : Fin (L + 1) → ℝ) (K : ℝ) (J : ι) (r : Fin (L + 1)) (d : D) (z : Euc β) (g : Euc α) : ℝ :=
  part K (θ r) (from' θ (r + 1)) (F.dir θ d z r) (from' (F.dir θ d z) (r + 1)) (F.term J (F.dir θ d z r)) g

/-- The mean square of level `r`'s change of the weight, before smoothing. -/
def rise (K ρ : ℝ) (θ : Fin (L + 1) → ℝ) (r : Fin (L + 1)) : ℝ :=
  both K (from' θ r / ρ ^ 2) - both K (from' θ (r + 1) / ρ ^ 2)

omit [Fintype ι] in
theorem room (h : F.Sound θ Γ b2 l j) (hρ : 1 - θ 0 < ρ ^ 2) {r : Fin (L + 1)} (hr : r ≠ 0) :
    θ r + from' θ (r + 1) < ρ ^ 2 := by
  rw [← from_step]; exact (from_le h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 hr).trans_lt hρ

omit [Fintype ι] in
theorem measurable_from (h : F.Sound θ Γ b2 l j) (n : ℕ) : Measurable fun p : D × Euc β => from' (F.dir θ p.1 p.2) n :=
  Finset.measurable_sum _ fun r _ => measurable_dir h r

theorem measurable_part (h2 : PartSum) {X : Type} [MeasurableSpace X] (K : ℝ) {t t' : ℝ} (h0 : 0 ≤ t) (h0' : 0 ≤ t')
    (h1 : t + t' < 1) {a b c e : X → Euc α} (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (he : Measurable e) : Measurable fun x => part K t t' (a x) (b x) (c x) (e x) := by
  have := (h2 α K t t' h0 h0' h1).1
  generalize part (α := α) K t t' = f at this ⊢
  exact this.comp (ha.prodMk (hb.prodMk (hc.prodMk he)))

omit [Fintype ι] in
theorem measurable_piece (h2 : PartSum) (h : F.Sound θ Γ b2 l j) {r : Fin (L + 1)} (hr : θ r + from' θ (r + 1) < 1)
    (J : ι) : Measurable fun p : D × Euc β × Euc α => piece F θ K J r p.1 p.2.1 p.2.2 := by
  have h0 := h.2.2.2.2.2.2.2.1
  have m1 : Measurable fun p : D × Euc β × Euc α => F.dir θ p.1 p.2.1 r :=
    comp₂ (fun d z => F.dir θ d z r) (measurable_dir h r) measurable_fst measurable_snd.fst
  have m2 : Measurable fun p : D × Euc β × Euc α => from' (F.dir θ p.1 p.2.1) (r + 1) :=
    comp₂ (fun d z => from' (F.dir θ d z) (r + 1)) (measurable_from h _) measurable_fst measurable_snd.fst
  have m3 : Measurable fun p : D × Euc β × Euc α => F.term J (F.dir θ p.1 p.2.1 r) :=
    Measurable.fun_comp (F.term J).continuous.measurable m1
  unfold piece
  exact measurable_part h2 K (h0 r) (from_nonneg h0 _) hr m1 m2 m3 measurable_snd.snd

theorem piece_blind (hS : F.LateShape) {J : ι} {r : Fin (L + 1)} (hJ : F.level J ≤ r) (d : D) (z z' : Euc β) (g : Euc α)
    (hz : z - z' ∈ (F.V (F.level J))ᗮ) : piece F θ K J r d z g = piece F θ K J r d z' g := by
  have e : ∀ r', r ≤ r' → F.dir θ d z r' = F.dir θ d z' r' := fun r' hr' => by
    have := hS.2.1 d r' _ (Submodule.orthogonal_le (hS.1 (hJ.trans hr')) hz)
    rw [map_sub, sub_eq_zero] at this
    rw [Frame.dir, Frame.dir, this]
  have e' : from' (F.dir θ d z) (r + 1) = from' (F.dir θ d z') (r + 1) := sum_congr rfl fun r' hr' => e r' (by
    simp only [mem_filter, mem_univ, true_and] at hr'
    exact Fin.le_def.2 (by omega))
  rw [piece, piece, e r le_rfl, e']

theorem term_inner (hS : F.LateShape) {J : ι} {r : Fin (L + 1)} (hJ : F.level J ≤ r) (d : D) (z : Euc β) (x : Euc α) :
    ⟪F.term J x, from' (F.dir θ d z) (r + 1)⟫_ℝ = 0 :=
  inner_from (fun r' hr' => hS.2.2.1 J r' (hJ.trans_lt hr')) (hS.2.2.2.2.1 J x) d z

theorem piece_mean (h3 : PartMean) (h : F.Sound θ Γ b2 l j) (hS : F.LateShape) {r : Fin (L + 1)}
    (hr : θ r + from' θ (r + 1) < 1) {J : ι} (hJ : F.level J ≤ r) (d : D) (z : Euc β) (g : Euc α) :
    Integrable (fun y => piece F θ K J r d z (mix (F.U J) g y)) (normal α) ∧
      ∫ y, piece F θ K J r d z (mix (F.U J) g y) ∂normal α = 0 :=
  h3 α K _ _ _ _ _ _ g (h.2.2.2.2.2.2.2.1 r) (from_nonneg h.2.2.2.2.2.2.2.1 _) hr (hS.2.2.2.2.1 J _) (term_inner hS hJ d z _)

theorem piece_sum (h2 : PartSum) (h : F.Sound θ Γ b2 l j) (hS : F.LateShape) {r : Fin (L + 1)}
    (hr : θ r + from' θ (r + 1) < 1) {d : D} {z : Euc β} (hg : Good F θ d z) (g : Euc α) :
    ∑ J with F.level J ≤ r, piece F θ K J r d z g = cut K (from' θ r) ⟪from' (F.dir θ d z) r, g⟫_ℝ -
      cut K (from' θ (r + 1)) ⟪from' (F.dir θ d z) (r + 1), g⟫_ℝ := by
  have h0 := h.2.2.2.2.2.2.2.1
  obtain ⟨-, a, b⟩ := h2 α K _ _ (h0 r) (from_nonneg h0 _) hr
  simp only [piece]
  rw [← a, (hS.2.2.2.2.2 r _ (dir_mem d z r)).1, b _ _ _ (norm_dir h hg r), from_step θ r, from_step (F.dir θ d z) r,
    inner_add_left]

omit [Fintype ι] in
theorem dir_inner (h : F.Sound θ Γ b2 l j) (d : D) (z : Euc β) (r : Fin (L + 1)) :
    ⟪F.dir θ d z r, from' (F.dir θ d z) (r + 1)⟫_ℝ = 0 :=
  inner_from (fun _ hr' => h.2.2.2.2.2.1 hr'.ne) (dir_mem d z r) d z

omit [Fintype ι] in
/-- The mean square of the function before smoothing. -/
theorem long_norm (h5 : PartNorm) (h : F.Sound θ Γ b2 l j) (hρ0 : 0 < ρ) {r : Fin (L + 1)}
    (hr : θ r + from' θ (r + 1) < ρ ^ 2) (hθ : 0 < θ r) {d : D} {z : Euc β} (hg : Good F θ d z) {e : Euc α}
    (he : ⟪e, from' (F.dir θ d z) (r + 1)⟫_ℝ = 0) : 0 ≤ rise K ρ θ r ∧
    ∫⁻ g, ‖part K (θ r / ρ ^ 2) (from' θ (r + 1) / ρ ^ 2) (ρ⁻¹ • F.dir θ d z r) (ρ⁻¹ • from' (F.dir θ d z) (r + 1))
      (ρ⁻¹ • e) g‖ₑ ^ 2 ∂normal α ≤ ENNReal.ofReal (‖e‖ ^ 2 / θ r * rise K ρ θ r) := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have sc : ∀ x : Euc α, ‖ρ⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 / ρ ^ 2 := fun x => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, inv_mul_eq_div]
  obtain ⟨a, b⟩ := h5 α K (θ r / ρ ^ 2) (from' θ (r + 1) / ρ ^ 2) (ρ⁻¹ • F.dir θ d z r)
    (ρ⁻¹ • from' (F.dir θ d z) (r + 1)) (ρ⁻¹ • e) (by positivity) (by rwa [← add_div, div_lt_one hρ2])
    (by rw [sc, norm_dir h hg]) (by rw [sc, norm_from h hg])
    (by rw [inner_smul_left, inner_smul_right, dir_inner h, mul_zero, mul_zero])
    (by rw [inner_smul_left, inner_smul_right, he, mul_zero, mul_zero])
  rw [← add_div, ← from_step] at a b
  rw [sc, div_div_div_cancel_right₀ hρ2.ne'] at b
  exact ⟨sub_nonneg.2 a, b⟩

theorem sum_lintegral_le {X κ : Type} [MeasurableSpace X] (μ : Measure X) (t : Finset κ) (c : κ → ℝ≥0∞)
    (f : κ → X → ℝ≥0∞) : ∑ i ∈ t, c i * ∫⁻ x, f i x ∂μ ≤ ∫⁻ x, ∑ i ∈ t, c i * f i x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    simp only [sum_insert hi]
    exact (add_le_add (lintegral_const_mul_le _ _) ih).trans (le_lintegral_add _ _)

/-- The mean squares under the shifted density, summed over the coalitions up to level `r`. -/
theorem sum_squares (h1 : TiltBound) (h2 : PartSum) (h4 : PartSmooth) (h5 : PartNorm) (h : F.Sound θ Γ b2 l j) (hj : 0 < j)
    (hS : F.LateShape) (hs : 1 < s) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hρ : ρ ^ 2 = (s - 1) / (s + 1)) {r : Fin (L + 1)}
    (hr : θ r + from' θ (r + 1) < ρ ^ 2) (hθ : 0 < θ r) (U : ι → Submodule ℝ (Euc α)) :
    ∑ J with F.level J ≤ r, ENNReal.ofReal (1 / F.cost J) * ∫⁻ d, ∫⁻ z, ∫⁻ g, ∫⁻ y,
        ENNReal.ofReal (ratio (F.B d) z (mix (U J) g y)) * ‖piece F θ K J r d z g‖ₑ ^ 2
          ∂normal α ∂normal α ∂normal β ∂F.data ≤ ENNReal.ofReal (exp ((s - 1) * b2 / 2) * rise K ρ θ r) := by
  have := h.1
  have h0 := h.2.2.2.2.2.2.2.1
  have hρ2 : 0 < ρ ^ 2 := by positivity
  refine (sum_lintegral_le _ _ _ _).trans ((lintegral_mono
    (g := fun _ => ENNReal.ofReal (exp ((s - 1) * b2 / 2) * rise K ρ θ r)) fun d => ?_).trans (by simp))
  obtain ⟨N, mN, hN, hB⟩ := h1 α β (F.B d) s ρ hs hρ0.le hρ
  rw [frob_eq h] at hN
  refine (sum_lintegral_le _ _ _ _).trans ((lintegral_mono_ae (g := fun z => N z * ENNReal.ofReal (rise K ρ θ r)) ?_).trans ?_)
  · filter_upwards [ae_good h hj d] with z hg
    have hc : 0 ≤ rise K ρ θ r := (long_norm h5 h hρ0 hr hθ hg (e := 0) (inner_zero_left _)).1
    have one : ∀ J, F.level J ≤ r → ∫⁻ g, ∫⁻ y, ENNReal.ofReal (ratio (F.B d) z (mix (U J) g y)) *
        ‖piece F θ K J r d z g‖ₑ ^ 2 ∂normal α ∂normal α ≤
          N z * ENNReal.ofReal (‖F.term J (F.dir θ d z r)‖ ^ 2 / θ r * rise K ρ θ r) := fun J hJ => by
      have he := term_inner (θ := θ) hS hJ d z (F.dir θ d z r)
      have hm : Measurable fun y => part K (θ r / ρ ^ 2) (from' θ (r + 1) / ρ ^ 2) (ρ⁻¹ • F.dir θ d z r)
          (ρ⁻¹ • from' (F.dir θ d z) (r + 1)) (ρ⁻¹ • F.term J (F.dir θ d z r)) y :=
        measurable_part h2 K (by positivity) (div_nonneg (from_nonneg h0 _) hρ2.le) (by
          rw [← add_div, div_lt_one hρ2]; exact hr) measurable_const measurable_const measurable_const measurable_id
      refine le_trans (lintegral_mono fun g => lintegral_mono fun y => ?_)
        ((hB (U J) z _ hm.enorm).trans (mul_le_mul_right (long_norm h5 h hρ0 hr hθ hg he).2 _))
      exact mul_le_mul_right (pow_le_pow_left' (h4 α K _ _ ρ _ _ _ g hρ0 hρ1 hr (norm_dir h hg r) (norm_from h hg _)
        (dir_inner h d z r) he) 2) _
    refine (sum_le_sum fun J hJ => mul_le_mul_right (one J (mem_filter.1 hJ).2) _).trans ?_
    have hc' := fun J => (hS.2.2.2.1 J).le
    simp only [mul_left_comm _ (N z), ← mul_sum]
    refine mul_le_mul_right ?_ _
    rw [sum_congr rfl fun J _ => (ENNReal.ofReal_mul (one_div_nonneg.2 (hc' J))).symm,
      ← ENNReal.ofReal_sum_of_nonneg fun J _ => by have := hc' J; positivity]
    refine ENNReal.ofReal_le_ofReal ?_
    have t := (hS.2.2.2.2.2 r _ (dir_mem (θ := θ) d z r)).2
    rw [norm_dir h hg, ← div_le_one hθ, sum_div] at t
    calc _ = (∑ J with F.level J ≤ r, ‖F.term J (F.dir θ d z r)‖ ^ 2 / F.cost J / θ r) * rise K ρ θ r := by
          rw [sum_mul]; exact sum_congr rfl fun J _ => by ring
      _ ≤ _ := mul_le_of_le_one_left hc t
  · rw [lintegral_mul_const _ mN, ENNReal.ofReal_mul (exp_pos _).le]
    exact mul_le_mul_left hN _

end LowerBounds.Reject.Masked.Late
