import LowerBounds.Reject.Masked.Proof.FinalBasic
/-! # The steps joined -/
noncomputable section
namespace LowerBounds.Reject.Masked
open MeasureTheory ProbabilityTheory Real Finset Final
open LowerBounds.Reject.Gauss (discount)
open scoped ENNReal NNReal InnerProductSpace

/-- The bound with smaller losses, from the steps in standard units. -/
theorem sharp_of (hL : LateStep) (hE : EarlyStep) (hW : WeighStep) (h1 : PassSame) (h2 : FrameSound) (h3 : FrameEarly)
    (h4 : FrameShape) (h5 : FrameLate) : Sharp := by
  intro T R n M L D ι _ _ _ S X Ξ τ ε K κ lam ς α α' s j l ω x₁ x₂ hS hX hpad hΞ hε hk hK hκ hlam hgap hpeak hς hα hs
    b late ϱ hj hκj hl hjw hα' hϱ hω hx₁ hx₂ hκb hx
  have hτ : 0 < τ := hS.2.2.2.2.2.1
  obtain ⟨hT, hv, eb, eb'⟩ := of_shift (T := T) (v := value Ξ) (b₀ := S.base τ) hκ
    (hκb.trans_eq (mul_right_comm _ _ _))
  have hθ : 0 < X.share Ξ 0 := by
    by_contra h
    have h' : 1 ≤ late := by simp only [late]; linarith
    have : 1 ≤ (s + 1) / (s - 1) := (one_le_div (by linarith)).2 (by linarith)
    exact absurd hϱ (not_lt.2 (one_le_mul_of_one_le_of_one_le this h'))
  have hl' : ∀ r, T ^ 2 * (value Ξ * S.base τ) * τ * S.weight τ r / n ≤ l := fun r => eb ▸ hl r
  have hF := h2 T R n M L D ι S X Ξ τ ς j l hS hX hΞ hpeak hς hj (by positivity) hθ hl' hjw
  have hj0 : 0 < j := by linarith
  have l0 : 0 ≤ l := by
    obtain ⟨hn, r, -⟩ := exists_weight (S := S) (τ := τ) (right_ne_zero_of_mul hv.ne')
    exact le_trans (by have := weight_nonneg (S := S) hτ r; positivity) (hl' r)
  have hα0 : 0 < α' := hα.symm.pos
  have hω0 : 0 ≤ ω := by
    have hal : 0 ≤ α' * l := by positivity
    have a : 1 ≤ 1 / √(1 - α' * l) := (one_le_div (sqrt_pos.2 (by linarith))).2 (sqrt_le_one.2 (by linarith))
    have a' : 1 ≤ 1 / √(1 - 2 * α' * l) := (one_le_div (sqrt_pos.2 (by linarith))).2 (sqrt_le_one.2 (by linarith))
    exact nonneg_of_mul_nonneg_right ((one_le_exp_iff.1 (by linarith)) : 0 ≤ α' * ω) hα0
  have ht := tail_pos K
  have hx0 : 0 < x₁ := lt_of_lt_of_le (by positivity) hx₁
  have hx0' : 0 ≤ x₂ := le_trans (by positivity) hx₂
  rw [← h1 T R n M L D ι S X Ξ τ hS]
  set F := frame S X Ξ
  have hp := pass_le_one hF
  rcases le_total F.pass (ENNReal.ofReal (exp (-κ))) with h | h
  · refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [le_div_iff₀ (mul_pos (by linarith) (by linarith))]
    exact (mul_le_of_le_one_right (exp_pos _).le (mul_le_one₀ (by linarith) (by linarith) (by linarith))).trans
      (exp_le_exp.2 (by linarith))
  have hP : exp (-κ) ≤ F.pass.toReal := (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hp)).1 h
  have hprod : κ ≤ depth K κ * √(T ^ 2 * (value Ξ * S.base τ)) *
      ∏ r, discount n (j * τ * if r = 0 then ς else 1) (S.weight τ) ^ (X.share Ξ r / 2) := by
    have := prod_levels (θ := X.share Ξ) (a := discount n (j * τ * ς) (S.weight τ))
      (discount_pos (n := n) (t := j * τ) (by positivity) (weight_nonneg (S := S) hτ) fun r => by linarith [hjw r])
      hF.2.2.2.2.2.2.2.2.1
    simp only [mul_ite, mul_one, apply_ite (fun t => discount (n : ℝ) t (S.weight τ))]
    rw [this, eb']
    simpa only [late, sub_sub_cancel] using hκb
  refine finish hp
    (hL _ _ ι D T L F _ _ _ l j ε K s hF hj0 (h4 T R n M L D ι S X Ξ hX hpad hΞ) (h5 T R n M L D ι S X Ξ τ ε hS hX hΞ hε hk)
      hε hs hϱ)
    (hE _ _ ι D T L F _ _ _ l j ε K lam x₁ _ hF hj0 (h3 T R n M L D ι S X Ξ τ ε lam hS hX hΞ hlam hgap hk) hε hlam hθ hx0
      (by linarith) (Or.inl rfl))
    ((hW _ _ ι D T L F _ _ _ l j K κ hF hK hκ hprod).2 α α' ω hα hκj hα' hω) (exp_pos _).le ?_ ?_ hx0.le hx0' hx
  · have e : √(ε * F.pass.toReal) ≤ √(ε * exp κ) * F.pass.toReal := by
      have h0 : 0 ≤ F.pass.toReal := ENNReal.toReal_nonneg
      rw [← sqrt_sq h0, ← sqrt_mul (by positivity), sqrt_sq h0]
      refine sqrt_le_sqrt ?_
      have : 1 ≤ exp κ * F.pass.toReal := by
        have := mul_le_mul_of_nonneg_left hP (exp_pos κ).le
        rwa [← exp_add, add_neg_cancel, exp_zero] at this
      nlinarith [mul_nonneg hε.le h0]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hx₂ ENNReal.toReal_nonneg)
    rw [← eb]
    calc _ ≤ 2 * (√(ε * exp κ) * F.pass.toReal) * exp ((s - 1) * b ^ 2 / 4) *
          √(both K ϱ * ∑ r with r ≠ 0 ∧ X.share Ξ r ≠ 0, ∑ J with X.level J ≤ r, (1 + 1 / X.pad J)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le) (sqrt_nonneg _)
      _ = _ := by ring
  · rw [div_le_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (by positivity) hx₁ 2
    rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity), ← mul_div_assoc, div_le_iff₀ hlam] at this
    rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    linarith

/-- The bound as the claim states it has larger losses. -/
theorem lowerBound_of (h : Sharp) : LowerBound := by
  intro T R n M L D ι _ _ _ S X Ξ τ ε K κ lam ς α α' s s' ℓ hS hX hpad hΞ hε hk hK hκ hlam hgap hpeak hς hα hs
    b late j ϱ ω x₁ x₂ hl hjw hα' hsl hϱ hκb hx
  have hτ : 0 < τ := hS.2.2.2.2.2.1
  obtain ⟨hT, hv, eb, -⟩ := of_shift (T := T) (v := value Ξ) (b₀ := S.base τ) hκ (hκb.trans_eq (mul_right_comm _ _ _))
  have hs1 : 1 < s := hs.lt
  have hs' : 1 < s' := hs.symm.lt
  have es : 2 * s' - 1 = (s + 1) / (s - 1) := by
    rw [hs.conjugate_eq]; field_simp [(sub_pos.2 hs1).ne']; ring
  have l0 : 0 < ℓ ^ 2 := by
    obtain ⟨hn, r, hr⟩ := exists_weight (S := S) (τ := τ) (right_ne_zero_of_mul hv.ne')
    have := (weight_nonneg (S := S) hτ r).lt_of_ne' hr
    have hb : 0 < b ^ 2 := eb ▸ by positivity
    exact lt_of_lt_of_le (by positivity) (hl r)
  have hα0 : 0 < α' := hα.symm.pos
  refine h T R n M L D ι S X Ξ τ ε K κ lam ς α α' s j (ℓ ^ 2) ω x₁ x₂ hS hX hpad hΞ hε hk hK hκ hlam hgap hpeak hς hα hs1
    (le_max_left _ _) (le_max_right _ _) hl hjw hα' (es ▸ hϱ) ?_ le_rfl ?_ hκb hx
  · have := loss_le (x := α' * ℓ ^ 2) (by positivity) (by linarith)
    rw [← mul_assoc] at this
    refine this.trans_eq (congrArg exp ?_)
    simp only [ω]; field_simp
  · rw [← es]
    have y0 : 0 < 1 - (s ^ 2 - s) * ℓ ^ 2 := by linarith
    have e1 : exp ((s - 1) * b ^ 2 / 4) ≤ (1 - (s ^ 2 - s) * ℓ ^ 2) ^ (-(b ^ 2 / (4 * s * ℓ ^ 2))) := by
      rw [rpow_def_of_pos y0, exp_le_exp]
      have := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos y0) (show 0 ≤ b ^ 2 / (4 * s * ℓ ^ 2) by positivity)
      have e : (1 - (s ^ 2 - s) * ℓ ^ 2 - 1) * (b ^ 2 / (4 * s * ℓ ^ 2)) = -((s - 1) * b ^ 2 / 4) := by
        have : ℓ ≠ 0 := fun h0 => by simp [h0] at l0
        field_simp; ring
      linarith
    have q1 : 0 < 1 - 1 / (2 * s') := by rw [sub_pos, div_lt_one (by positivity)]; linarith
    have q2 : 1 / (1 - 1 / (2 * s')) ≤ 2 := by
      rw [div_le_iff₀ q1]
      have : 1 / (2 * s') ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
      linarith
    have e2 : ∑ r with r ≠ 0 ∧ X.share Ξ r ≠ 0, ∑ J with X.level J ≤ r, (1 + 1 / X.pad J) ≤
        X.crowd Ξ (1 / (1 - 1 / (2 * s'))) := sum_le_sum fun r _ =>
      sum_le_crowd _ (fun J => by have := hpad J; positivity) (by positivity) q2
    have := both_nonneg K ϱ
    simp only [x₂]
    gcongr

/-- The first level alone. -/
theorem firstLevel_of (hE : EarlyStep) (hW : WeighStep) (h1 : PassSame) (h2 : FrameSound) (h3 : FrameEarly) :
    FirstLevel := by
  intro T R n M D ι _ _ _ S X Ξ τ ε K κ lam ς hS hX hΞ hε hk hK hκ hlam hgap hpeak hς b j x₁ hjw hκb hx
  have hτ : 0 < τ := hS.2.2.2.2.2.1
  obtain ⟨hT, hv, -, eb'⟩ := of_shift (T := T) (v := value Ξ) (b₀ := S.base τ) hκ (hκb.trans_eq (mul_right_comm _ _ _))
  have hθ : X.share Ξ 0 = 1 := by
    have e : ∀ h, (X.fresh 0).starProjection (Ξ h) = Ξ h := fun h => by
      simpa using Chain.sum_fresh X (Chain.shift_mem hΞ h)
    have : ∑ h, ‖Ξ h‖ ^ 2 ≠ 0 := fun h0 => by simp [value, h0] at hv
    simp only [Chain.share, e, div_self this]
  have hF := h2 T R n M 0 D ι S X Ξ τ ς j (∑ r, T ^ 2 * (value Ξ * S.base τ) * τ * S.weight τ r / n) hS hX hΞ hpeak hς
    (le_max_left _ _) (by positivity) (by rw [hθ]; exact one_pos)
    (fun r => single_le_sum (f := fun r => T ^ 2 * (value Ξ * S.base τ) * τ * S.weight τ r / n)
      (fun r _ => by have := weight_nonneg (S := S) hτ r; positivity) (mem_univ r)) hjw
  have hj0 : 0 < j := lt_of_lt_of_le one_pos (le_max_left _ _)
  have ht := tail_pos K
  have hx0 : 0 < x₁ := by positivity
  rw [← h1 T R n M 0 D ι S X Ξ τ hS]
  set F := frame S X Ξ
  have hprod : κ ≤ depth K κ * √(T ^ 2 * (value Ξ * S.base τ)) *
      ∏ r : Fin 1, discount n (j * τ * if r = 0 then ς else 1) (S.weight τ) ^ (X.share Ξ r / 2) := by
    rw [Fin.prod_univ_one, if_pos rfl, hθ, ← sqrt_eq_rpow, eb']; exact hκb
  have hlate : F.pass ≤ F.passLate (X.share Ξ) K + ENNReal.ofReal 0 := by
    have : ∀ d z g, cut K (1 - X.share Ξ 0) ⟪∑ r with r ≠ 0, F.dir (X.share Ξ) d z r, g⟫_ℝ = 1 := fun d z g => by
      rw [show ({r | r ≠ 0} : Finset (Fin 1)) = ∅ by decide, hθ]
      simp [cut, ht.ne']
    simp only [pass_eq hF, Frame.passLate, this, mul_one, ENNReal.ofReal_zero, add_zero, le_refl]
  have := finish (x₂ := 0) (pass_le_one hF) hlate
    (hE _ _ ι D T 0 F _ _ _ _ j ε K lam x₁ _ hF hj0 (h3 T R n M 0 D ι S X Ξ τ ε lam hS hX hΞ hlam hgap hk) hε hlam
      (by rw [hθ]; exact one_pos) hx0 hx (Or.inr ⟨hθ, rfl⟩))
    ((hW _ _ ι D T 0 F _ _ _ _ j K κ hF hK hκ hprod).1 hθ (le_max_right _ _)) (exp_pos _).le (by simp) ?_ hx0.le le_rfl
    (by linarith)
  · rwa [sub_zero, ← sq] at this
  · rw [div_le_iff₀ (by positivity)]
    have e : x₁ ^ 2 = (1 + √(1 / tail K)) ^ 2 * (T * ε / lam) := by
      simp only [x₁]; rw [mul_pow, sq_sqrt (show 0 ≤ T * ε / lam by positivity)]
    have : x₁ * (lam * x₁) = lam * x₁ ^ 2 := by ring
    rw [this, e]; exact le_of_eq (by field_simp)

end LowerBounds.Reject.Masked
