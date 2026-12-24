import LowerBounds.Reject.Masked.Proof.View
import LowerBounds.Reject.Masked.Proof.Chain
import LowerBounds.Reject.Checked.Proof.Joint
/-! # A coalition that misses one signer sees all shifted pieces

Two values of the hidden vectors that differ only in what the coalition lacks give two densities of the view and two
densities of the shifted pieces. Both pairs lie at the same Hellinger distance. -/
noncomputable section
namespace LowerBounds.Reject.Masked.ErrorEarly
open MeasureTheory ProbabilityTheory Real Finset Function View
open LowerBounds.Reject.Gauss (Vec hell)
open scoped ENNReal NNReal InnerProductSpace

variable {T R n M L : ℕ} {D ι : Type} [MeasurableSpace D] [Fintype ι] [DecidableEq ι]

/-- The density of one piece, as a real number. -/
def pd (S : Model T R n M D) (w : Vec R n) : ℝ := ∏ rk, gaussianPDFReal 0 (S.width rk.1 ^ 2 / T).toNNReal (w rk)

theorem pd_pos {S : Model T R n M D} (hw : ∀ r, 0 < S.width r) (h : Fin T) (w : Vec R n) : 0 < pd S w :=
  prod_pos fun rk _ => gaussianPDFReal_pos _ _ _ (var_ne S hw h rk.1)

theorem measurable_pd (S : Model T R n M D) : Measurable (pd S) :=
  Finset.measurable_prod _ fun rk _ => (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply rk)

/-- The distance at a tuple of pieces, when the second value moves the shown sum by `δ`. -/
def gap (S : Model T R n M D) (h : Fin T) (d : D) (E E' : Fin M → Vec R n) (δ : Vec R n) (w : Fin T → Vec R n) : ℝ≥0∞ :=
  ENNReal.ofReal (hell (S.acc d E w) (S.acc d E' (update w h (w h - δ)) * (pd S (w h - δ) / pd S (w h))))

theorem measurable_hell {X : Type} [MeasurableSpace X] {a b : X → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => ENNReal.ofReal (hell (a x) (b x)) := ((ha.sqrt.sub hb.sqrt).pow_const 2).ennreal_ofReal

theorem measurable_gap {S : Model T R n M D} {τ : ℝ} (hS : S.Ok τ) (h : Fin T) (d : D) (E E' : Fin M → Vec R n)
    (δ : Vec R n) : Measurable (gap S h d E E' δ) := by
  have h1 : Measurable fun w : Fin T → Vec R n => w h - δ := by fun_prop
  have ac : ∀ (E : Fin M → Vec R n) {w : (Fin T → Vec R n) → Fin T → Vec R n}, Measurable w →
      Measurable fun x => (S.acc d E (w x) : ℝ) := fun E _ hw =>
    (hS.2.2.1.comp (measurable_const.prodMk (measurable_const.prodMk hw))).coe_nnreal_real
  exact measurable_hell (ac E measurable_id) ((ac E' (meas_update h measurable_id h1)).mul
    (((measurable_pd S).comp h1).div ((measurable_pd S).comp (measurable_pi_apply h))))

theorem dens_single (S : Model T R n M D) (h : Fin T) (d : D) (E : Fin M → Vec R n) (x : Fin T → Vec R n) (z : Vec R n) :
    (dens S {h} h d E x z).toReal = pd S (solve S h d E x z) * S.acc d E (update x h (solve S h d E x z)) := by
  simp only [View.dens, Finset.piecewise_singleton, cell, solve, update_idem, lintegral_const, measure_univ, mul_one,
    ENNReal.toReal_mul, ENNReal.coe_toReal, pieceDens]
  rw [ENNReal.toReal_ofReal (prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _)]
  rfl

/-- The distance between the two densities of the view. -/
theorem view_side {S : Model T R n M D} {τ : ℝ} (hS : S.Ok τ) (h : Fin T) (d : D) {E E' : Fin M → Vec R n} {δ : Vec R n}
    (hδ : ∀ w, S.shown d E' w = S.shown d E w + δ) :
    ∫⁻ x, ∫⁻ z, ENNReal.ofReal (hell (dens S {h} h d E x z).toReal (dens S {h} h d E' x z).toReal) ∂volume ∂S.pieces =
      ∫⁻ w, gap S h d E E' δ w ∂S.pieces := by
  have hw := hS.2.2.2.2.1
  have hm := measurable_gap hS h d E E' δ
  have e := Gauss.lintegral_update (fun _ : Fin T => piece S) h (piece S) hm
  rw [update_eq_self] at e
  rw [pieces_eq, e, lintegral_lintegral_swap (f := fun a x => gap S h d E E' δ (update x h a))
    (hm.comp (meas_update h measurable_snd measurable_fst)).aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [lintegral_solve hw h d E x (f := fun a => gap S h d E E' δ (update x h a)) (hm.comp (measurable_update x))]
  refine lintegral_congr fun z => ?_
  have s' : solve S h d E' x z = solve S h d E x z - δ := by rw [solve, solve, hδ, sub_add_eq_sub_sub]
  have hp := pd_pos hw h (solve S h d E x z)
  rw [dens_single, dens_single, s', gap, pieceDens, ← pd, ← ENNReal.ofReal_mul hp.le, ← Checked.hell_mul hp.le]
  simp only [update_self, update_idem]
  congr 2
  field_simp

/-- The ratio of two densities of a piece, in standard units. -/
theorem pd_ratio {S : Model T R n M D} (hw : ∀ r, 0 < S.width r) (h : Fin T) (y e : Fin R × Fin n → ℝ) :
    pd S (fun c => S.width c.1 / √T * y c - S.width c.1 / √T * e c) / pd S (fun c => S.width c.1 / √T * y c) =
      exp (∑ c, e c * y c - (∑ c, e c ^ 2) / 2) := by
  have hT : (0 : ℝ) < T := by exact_mod_cast h.pos
  rw [pd, pd, ← prod_div_distrib, sum_div, ← sum_sub_distrib, exp_sum]
  refine prod_congr rfl fun c _ => ?_
  have h1 := hw c.1
  have hv : (((S.width c.1 ^ 2 / T).toNNReal : ℝ≥0) : ℝ) = (S.width c.1 / √T) ^ 2 := by
    rw [Real.coe_toNNReal _ (by positivity), div_pow, sq_sqrt hT.le]
  have hs : 0 < S.width c.1 / √T := by positivity
  simp only [gaussianPDFReal, hv]
  rw [mul_div_mul_left _ _ (by positivity), ← exp_sub]
  congr 1
  field_simp
  ring

theorem pieces_shift (S : Model T R n M D) (h : Fin T) (y e : Euc (Fin T × (Fin R × Fin n)))
    (h0 : ∀ i c, i ≠ h → e (i, c) = 0) :
    update (S.piecesOf y) h (S.piecesOf y h - fun c => S.width c.1 / √T * e (h, c)) = S.piecesOf (y - e) := by
  ext i c
  by_cases hi : i = h
  · subst hi
    simp only [update_self, Model.piecesOf, Pi.sub_apply, PiLp.sub_apply, mul_sub]
  · simp only [update_of_ne hi, Model.piecesOf, PiLp.sub_apply, h0 i c hi, sub_zero]

theorem pd_shift {S : Model T R n M D} (hw : ∀ r, 0 < S.width r) (h : Fin T) (y e : Euc (Fin T × (Fin R × Fin n)))
    (h0 : ∀ i c, i ≠ h → e (i, c) = 0) :
    pd S (S.piecesOf y h - fun c => S.width c.1 / √T * e (h, c)) / pd S (S.piecesOf y h) =
      exp (⟪e, y⟫_ℝ - ‖e‖ ^ 2 / 2) := by
  refine (pd_ratio hw h (fun c => y (h, c)) fun c => e (h, c)).trans ?_
  have one : ∀ f : Fin T × (Fin R × Fin n) → ℝ, ∑ p, e p * f p = ∑ c, e (h, c) * f (h, c) := fun f => by
    rw [Fintype.sum_prod_type, sum_eq_single h (fun i _ hi => sum_eq_zero fun c _ => by rw [h0 i c hi, zero_mul])
      fun hh => absurd (mem_univ h) hh]
  have i1 : ⟪e, y⟫_ℝ = ∑ p, e p * y p := by
    rw [PiLp.inner_apply]; exact sum_congr rfl fun p _ => by simp [mul_comm]
  have i2 : ‖e‖ ^ 2 = ∑ p, e p * e p := by
    rw [EuclideanSpace.real_norm_sq_eq]; exact sum_congr rfl fun p _ => sq _
  rw [i1, i2, one, one]
  simp only [sq]

theorem tilt_split {α : Type} [Fintype α] (a e z : Euc α) : exp (⟪a + e, z⟫_ℝ - ‖a + e‖ ^ 2 / 2) =
    exp (⟪a, z⟫_ℝ - ‖a‖ ^ 2 / 2) * exp (⟪e, z - a⟫_ℝ - ‖e‖ ^ 2 / 2) := by
  rw [← exp_add, inner_add_left, inner_sub_right, norm_add_sq_real, real_inner_comm a e]
  congr 1
  ring

theorem ratio_eq {α β : Type} [Fintype α] [Fintype β] (B : Euc β →L[ℝ] Euc α) (z : Euc β) (g : Euc α) :
    ratio B z g = exp (⟪B.adjoint g, z⟫_ℝ - ‖B.adjoint g‖ ^ 2 / 2) := by
  rw [ratio, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]

/-- The distance between two densities of the shifted pieces, when the shifts differ on signer `h` alone. -/
theorem shift_side {S : Model T R n M D} {τ : ℝ} (hS : S.Ok τ) (h : Fin T) (d : D) (E E' : Fin M → Vec R n)
    (v e : Euc (Fin T × (Fin R × Fin n))) (h0 : ∀ i c, i ≠ h → e (i, c) = 0) :
    ∫⁻ z, ENNReal.ofReal (hell (S.acc d E (S.piecesOf (z - v)) * exp (⟪v, z⟫_ℝ - ‖v‖ ^ 2 / 2))
      (S.acc d E' (S.piecesOf (z - (v + e))) * exp (⟪v + e, z⟫_ℝ - ‖v + e‖ ^ 2 / 2))) ∂normal _ =
      ∫⁻ w, gap S h d E E' (fun c => S.width c.1 / √T * e (h, c)) w ∂S.pieces := by
  have hm := measurable_gap hS h d E E' fun c => S.width c.1 / √T * e (h, c)
  rw [← S.preserving_piecesOf.lintegral_comp hm]
  have e1 := lintegral_shift v (F := fun z => gap S h d E E' (fun c => S.width c.1 / √T * e (h, c)) (S.piecesOf (z - v)))
    (hm.comp (S.preserving_piecesOf.measurable.comp (measurable_id.sub_const _)))
  simp only [add_sub_cancel_right] at e1
  rw [e1]
  refine lintegral_congr fun z => ?_
  rw [gap, pieces_shift S h _ e h0, pd_shift hS.2.2.2.2.1 h _ e h0, ← ENNReal.ofReal_mul (exp_pos _).le,
    ← Checked.hell_mul (exp_pos _).le, tilt_split, sub_add_eq_sub_sub, mul_comm (exp _) (S.acc d E _ : ℝ), mul_left_comm]

end LowerBounds.Reject.Masked.ErrorEarly
