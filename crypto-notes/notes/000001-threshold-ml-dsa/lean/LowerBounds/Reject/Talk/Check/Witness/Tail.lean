import LowerBounds.Reject.Talk.Check.Main
import LowerBounds.Reject.Talk.Witness.Mldsa
/-! # The cut's responses have Gaussian tails -/
noncomputable section
namespace LowerBounds.Reject.Talk.Check
open MeasureTheory ProbabilityTheory Real Function Set
open LowerBounds.Reject.Gauss (Vec State lintegral_pi_prod)
open scoped ENNReal NNReal

variable {T R n : ℕ} {D : Type} [MeasurableSpace D] {S : Setting T R n 1 D ℝ} {g : ℝ}

/-- On a keep, a coefficient of the response has at most `g` times the Gaussian moment. -/
theorem moment_keep (hS : S.Ok) (h : S.gauss.PiecesOk) (hg : 0 ≤ g) (j : Fin T) (d : D) (rk : Fin R × Fin n) (t : ℝ) :
    ∫⁻ p, (keeps (cutKeep S g) j d).indicator 1 p *
        ENNReal.ofReal (exp (t * (p.1.2 + S.gauss.mul (S.chal d 0) p.1.1) rk)) ∂(S.gauss.stateDist j).prod uniform ≤
      ENNReal.ofReal (g * exp (S.gauss.pieceVar j rk.1 * t ^ 2 / 2)) := by
  have hm : MeasurableSet (keeps (cutKeep S g) j d) :=
    measurable_prodMk_left (measurableSet_keeps (measurable_cutKeep hS g) j)
  have h0 : Measurable fun z : Vec R n => ENNReal.ofReal (exp (t * z rk)) := by fun_prop
  have h1 := h0.comp (measurable_one_resp (S := S) (S.chal d 0))
  have h2 : Measurable fun p : Hold R n ℝ => (keeps (cutKeep S g) j d).indicator (1 : Hold R n ℝ → ℝ≥0∞) p *
      ENNReal.ofReal (exp (t * (p.1.2 + S.gauss.mul (S.chal d 0) p.1.1) rk)) :=
    (measurable_one.indicator hm).mul (h1.comp measurable_fst)
  have h3 : Measurable fun s : State R n => ENNReal.ofReal (S.gauss.ratio j (S.chal d 0) s) *
      ENNReal.ofReal (exp (t * (s.2 + S.gauss.mul (S.chal d 0) s.1) rk)) :=
    (S.gauss.measurable_ratio j _).ennreal_ofReal.mul h1
  rw [lintegral_prod _ h2.aemeasurable]
  calc _ ≤ ∫⁻ s, ENNReal.ofReal g * (ENNReal.ofReal (S.gauss.ratio j (S.chal d 0) s) *
          ENNReal.ofReal (exp (t * (s.2 + S.gauss.mul (S.chal d 0) s.1) rk))) ∂S.gauss.stateDist j := by
        refine lintegral_mono fun s => ?_
        simp only
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul hg]
        refine mul_le_mul_left ((lintegral_indicator_one (measurable_prodMk_left (x := s) hm)).trans_le ?_) _
        exact le_of_eq_of_le (by rfl) ((uniform_le (min_le_left _ _)).trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
    _ = ENNReal.ofReal g * ∫⁻ z, ENNReal.ofReal (exp (t * z rk)) ∂S.gauss.pieceDist j := by
        rw [lintegral_const_mul _ h3, S.gauss.lintegral_stateDist j (S.chal d 0) h h3,
          S.gauss.lintegral_pieceDist j h h0]
        simp only [sub_add_cancel, ← mul_assoc, ← ENNReal.ofReal_mul (S.gauss.pieceDensity_nonneg j _),
          S.gauss.density_mul_ratio j _ h, lintegral_const, measure_univ, mul_one]
    _ = _ := by
        have h4 : Measurable fun a : ℝ => ENNReal.ofReal (exp (t * a)) := by fun_prop
        have h5 : ∫⁻ z, ENNReal.ofReal (exp (t * z rk)) ∂S.gauss.pieceDist j =
            ∫⁻ a, ENNReal.ofReal (exp (t * a)) ∂gaussianReal 0 (S.gauss.pieceVar j rk.1) :=
          (measurePreserving_eval (fun rk : Fin R × Fin n => gaussianReal 0 (S.gauss.pieceVar j rk.1)) rk).lintegral_comp h4
        rw [ENNReal.ofReal_mul hg, h5,
          ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal t) (ae_of_all _ fun _ => (exp_pos _).le)]
        have := congrFun (mgf_id_gaussianReal (μ := 0) (v := S.gauss.pieceVar j rk.1)) t
        simp only [mgf, id, zero_mul, zero_add] at this
        rw [this]

/-- Chernoff's bound for one coefficient of the sum of the responses, on the event that all parties keep. -/
theorem tail_keep (hS : S.Ok) (hu : S.coins = fun _ => uniform) (h : S.gauss.PiecesOk) (hg : 0 ≤ g) (d : D)
    (rk : Fin R × Fin n) (t a : ℝ) :
    S.play {x | (∀ i, x i ∈ keeps (cutKeep S g) i d) ∧ a ≤ t * ∑ i, resp S (S.chal d 0) x i rk} ≤
      ENNReal.ofReal (exp (-a) * ∏ i, g * exp (S.gauss.pieceVar i rk.1 * t ^ 2 / 2)) := by
  let f : Fin T → Hold R n ℝ → ℝ≥0∞ := fun i p => (keeps (cutKeep S g) i d).indicator 1 p *
    ENNReal.ofReal (exp (t * (p.1.2 + S.gauss.mul (S.chal d 0) p.1.1) rk))
  have h0 : Measurable fun z : Vec R n => ENNReal.ofReal (exp (t * z rk)) := by fun_prop
  have h1 := (h0.comp (measurable_one_resp (S := S) (S.chal d 0))).comp
    (measurable_fst : Measurable (Prod.fst : Hold R n ℝ → State R n))
  have hf : ∀ i, Measurable (f i) := fun i => (measurable_one.indicator
    (measurable_prodMk_left (measurableSet_keeps (measurable_cutKeep hS g) i))).mul h1
  have hF : Measurable fun x : Fin T → Hold R n ℝ => ∏ i, f i (x i) :=
    Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
  have mk := mul_meas_ge_le_lintegral (μ := S.play) (hF.const_mul (ENNReal.ofReal (exp (-a)))) 1
  rw [one_mul, lintegral_const_mul _ hF] at mk
  refine (measure_mono fun x hx => ?_).trans (mk.trans ?_)
  · simp only [mem_ofPred_eq, f, indicator_of_mem (hx.1 _), Pi.one_apply, one_mul]
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_sum,
      ← exp_add, ← Finset.mul_sum]
    exact ENNReal.one_le_ofReal.2 (one_le_exp (by have := hx.2; simp only [resp] at this; linarith))
  · rw [ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity, Setting.play, hu,
      lintegral_pi_prod _ hf]
    exact mul_le_mul_right (Finset.prod_le_prod' fun i _ => moment_keep hS h hg i d rk t) _

end LowerBounds.Reject.Talk.Check
