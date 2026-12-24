import LowerBounds.Reject.Rests.Proof.Defs
import LowerBounds.Reject.Masked.Proof.Gap
/-! # The gap of resampling along subspaces that are drawn at random -/
noncomputable section
namespace LowerBounds.Reject.Rests.TurnGap
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Masked LowerBounds.Reject.Masked.Gap
open scoped ENNReal NNReal InnerProductSpace

/-- The function `(exp x - 1) / x`, as a series. -/
def grow (x : ℝ) : ℝ := ∑' k : ℕ, x ^ k / (k + 1).factorial

theorem hasSum_grow (x : ℝ) : HasSum (fun k : ℕ => x ^ k / (k + 1).factorial) (grow x) := by
  refine (Summable.of_norm_bounded (Real.summable_pow_div_factorial |x|) fun k => ?_).hasSum
  rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_natCast]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast Nat.factorial_le k.le_succ)

theorem hasSum_shift (x : ℝ) : HasSum (fun k : ℕ => x ^ (k + 1) / (k + 1).factorial) (exp x - 1) := by
  simpa using (hasSum_nat_add_iff' 1).2 (hasSum_exp x)

theorem mul_grow (x : ℝ) : x * grow x = exp x - 1 :=
  ((hasSum_grow x).mul_left x).unique (by simpa only [pow_succ', mul_div_assoc] using hasSum_shift x)

variable {ι : Type} [Fintype ι]

theorem pos_grow {w : ι → ι → ℝ} (hw : Pos w) : Pos fun i j => grow (w i j) :=
  Pos.hasSum (fun k => (hw.pow k).div (Nat.cast_nonneg _)) fun _ _ => hasSum_grow _

theorem pos_rest {w y : ι → ι → ℝ} (hw : Pos w) (hy : Pos y) (hd : Pos fun i j => w i j - y i j) :
    Pos fun i j => exp (w i j) - exp (w i j - y i j) - y i j * grow (w i j) := by
  refine Pos.hasSum (M := fun k i j => (w i j - y i j) * (w i j ^ k - (w i j - y i j) ^ k) / (k + 1).factorial)
    (fun k => (hd.mul (pos_pow_sub hw hy hd k)).div (Nat.cast_nonneg _)) fun i j => ?_
  have := ((hasSum_shift (w i j)).sub (hasSum_shift (w i j - y i j))).sub ((hasSum_grow (w i j)).mul_left (y i j))
  rw [sub_sub_sub_cancel_right] at this
  exact this.congr_fun fun k => by ring

variable {β : Type} [Fintype β]

theorem pos_less {U W : Submodule ℝ (Euc β)} (h : U ≤ W) (a : ι → Euc β) : Pos fun i j => seen W a i j - seen U a i j := by
  refine ⟨fun i j => by simp only [seen_symm _ a i j], fun c => ?_⟩
  simp only [mul_sub, sum_sub_distrib, seen_form, sub_nonneg]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [← Submodule.starProjection_comp_starProjection_of_le h]
  exact U.norm_starProjection_apply_le _

theorem of_span {p : Lp ℝ 2 (normal β) → Prop} (hc : IsClosed {F | p F})
    (h : ∀ (n : ℕ) (c : Fin n → ℝ) (a : Fin n → Euc β), p (∑ i, c i • expLp (a i))) (F : Lp ℝ 2 (normal β)) : p F := by
  refine closure_minimal (t := {F | p F}) (fun G hG => ?_) hc (dense_exp F)
  obtain ⟨n, c, g, rfl⟩ := Submodule.mem_span_set'.1 hG
  choose a ha using fun i => (g i).2
  simpa only [Set.mem_ofPred_eq, ← ha] using h n c a

/-- Resampling in a larger subspace moves a function further. -/
theorem mono_Lp {U W : Submodule ℝ (Euc β)} (h : U ≤ W) (F : Lp ℝ 2 (normal β)) : ‖diff U F‖ ^ 2 ≤ ‖diff W F‖ ^ 2 := by
  refine of_span (p := fun F => ‖diff U F‖ ^ 2 ≤ ‖diff W F‖ ^ 2) (isClosed_le (by fun_prop) (by fun_prop)) (fun n c a => ?_) F
  simp only [norm_diff_sum]
  have := (((pos_seen Wᗮ a).exp.mul (pos_less h a)).mul (pos_grow (pos_less h a))).2 fun i => c i * exp (‖a i‖ ^ 2 / 2)
  refine mul_le_mul_of_nonneg_left (sub_nonneg.1 (this.trans_eq ?_)) zero_le_two
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  beta_reduce
  rw [mul_assoc (exp (seen _ _ _ _)), mul_grow, eq_sub_of_add_eq (seen_add U a i j), ← seen_add W a i j, add_sub_assoc,
    exp_add _ (_ - _)]
  ring

theorem norm_diff_le (U : Submodule ℝ (Euc β)) (F : Lp ℝ 2 (normal β)) : ‖diff U F‖ ≤ 2 * ‖F‖ := by
  rw [diff_apply]
  refine (norm_sub_le _ _).trans_eq ?_
  rw [LinearIsometry.norm_map, LinearIsometry.norm_map]; ring

variable {Ω : Type} [MeasurableSpace Ω] {U : Ω → Submodule ℝ (Euc β)}

theorem measurable_turn (hU : Measurable fun p : Ω × Euc β => (U p.1).starProjection p.2) :
    Measurable fun q : (Ω × Euc β) × Euc β => mix (U q.1.1) q.1.2 q.2 :=
  (measurable_fst.snd.sub (hU.comp measurable_fst)).add (hU.comp (measurable_fst.fst.prodMk measurable_snd))

theorem measurable_moved (hU : Measurable fun p : Ω × Euc β => (U p.1).starProjection p.2) {f : Ω → Euc β → ℝ}
    (hf : Measurable fun p : Ω × Euc β => f p.1 p.2) : Measurable fun ω => moved (U ω) (f ω) :=
  Measurable.lintegral_prod_right' (f := fun p : Ω × Euc β =>
      ∫⁻ y, ENNReal.ofReal ((f p.1 p.2 - f p.1 (mix (U p.1) p.2 y)) ^ 2) ∂normal β)
    (Measurable.lintegral_prod_right' (f := fun q : (Ω × Euc β) × Euc β =>
      ENNReal.ofReal ((f q.1.1 q.1.2 - f q.1.1 (mix (U q.1.1) q.1.2 q.2)) ^ 2))
      (((hf.comp measurable_fst).sub (hf.comp (measurable_fst.fst.prodMk (measurable_turn hU)))).pow_const 2).ennreal_ofReal)

theorem measurable_diff (hU : Measurable fun p : Ω × Euc β => (U p.1).starProjection p.2) (F : Lp ℝ 2 (normal β)) :
    Measurable fun ω => ‖diff (U ω) F‖ ^ 2 := by
  have hm := (Lp.stronglyMeasurable F).measurable
  have := (measurable_moved hU (f := fun _ => F) (hm.comp measurable_snd)).ennreal_toReal
  simpa only [moved, lintegral_diff _ hm (Lp.memLp F), Lp.toLp_coeFn, ENNReal.toReal_ofReal (sq_nonneg _)] using this

theorem gap_mean (μ : Measure Ω) [IsProbabilityMeasure μ] {W : Submodule ℝ (Euc β)} {lam : ℝ} (hle : ∀ ω, U ω ≤ W)
    (hU : Measurable fun p : Ω × Euc β => (U p.1).starProjection p.2)
    (hf : ∀ x, lam * ‖W.starProjection x‖ ^ 2 ≤ ∫ ω, ‖(U ω).starProjection x‖ ^ 2 ∂μ) (F : Lp ℝ 2 (normal β)) :
    Integrable (fun ω => ‖diff (U ω) F‖ ^ 2) μ ∧ lam * ‖diff W F‖ ^ 2 ≤ ∫ ω, ‖diff (U ω) F‖ ^ 2 ∂μ := by
  have bd : ∀ (F : Lp ℝ 2 (normal β)) ω {C : ℝ}, ‖F‖ ≤ C → ‖‖diff (U ω) F‖ ^ 2‖ ≤ (2 * C) ^ 2 := fun F ω C h => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_diff_le _ F).trans (by linarith)) 2
  have int : ∀ F : Lp ℝ 2 (normal β), Integrable (fun ω => ‖diff (U ω) F‖ ^ 2) μ := fun F =>
    Integrable.of_bound (measurable_diff hU F).aestronglyMeasurable _ (ae_of_all _ fun ω => bd F ω le_rfl)
  refine ⟨int F, of_span (p := fun F => lam * ‖diff W F‖ ^ 2 ≤ ∫ ω, ‖diff (U ω) F‖ ^ 2 ∂μ)
    (isClosed_le (by fun_prop) (continuous_iff_continuousAt.2 fun G => ?_)) (fun n c a => ?_) F⟩
  · refine continuousAt_of_dominated (bound := fun _ => (2 * (‖G‖ + 1)) ^ 2)
      (.of_forall fun F => (measurable_diff hU F).aestronglyMeasurable) ?_ (integrable_const _)
      (ae_of_all _ fun ω => by fun_prop)
    filter_upwards [continuous_norm.continuousAt.eventually_le_const (lt_add_one ‖G‖)] with F hF
    exact ae_of_all _ fun ω => bd F ω hF
  have iy : ∀ i j, Integrable (fun ω => seen (U ω) a i j) μ := fun i j => by
    have m : ∀ x, Measurable fun ω => (U ω).starProjection x := fun x => by
      have := hU.comp (measurable_prodMk_right (y := x)); exact this
    refine Integrable.of_bound ((m (a i)).inner (m (a j))).aestronglyMeasurable (‖a i‖ * ‖a j‖) (ae_of_all _ fun ω => ?_)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul ((U ω).norm_starProjection_apply_le _)
      ((U ω).norm_starProjection_apply_le _) (norm_nonneg _) (norm_nonneg _))
  have form : ∀ k : Fin n → Fin n → ℝ, Integrable (fun ω => ∑ i, ∑ j, k i j * seen (U ω) a i j) μ ∧
      ∫ ω, ∑ i, ∑ j, k i j * seen (U ω) a i j ∂μ = ∑ i, ∑ j, k i j * ∫ ω, seen (U ω) a i j ∂μ := fun k => by
    have h1 := fun i => integrable_finsetSum univ fun j _ => (iy i j).const_mul (k i j)
    refine ⟨integrable_finsetSum _ fun i _ => h1 i, ?_⟩
    rw [integral_finsetSum _ fun i _ => h1 i]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (iy i j).const_mul (k i j)]
    simp only [integral_const_mul]
  have hY : Pos fun i j => ∫ ω, seen (U ω) a i j ∂μ - lam * seen W a i j := by
    refine ⟨fun i j => by simp only [seen_symm _ a i j], fun c => ?_⟩
    have := hf (∑ i, c i • a i)
    simp only [← seen_form, (form fun i j => c i * c j).2] at this
    simp only [mul_sub, sum_sub_distrib, mul_left_comm _ lam, ← mul_sum, sub_nonneg]
    simpa only [← mul_sum] using this
  set c' : Fin n → ℝ := fun i => c i * exp (‖a i‖ ^ 2 / 2) with hc'
  have k1 := (hY.mul ((pos_seen Wᗮ a).exp.mul (pos_grow (pos_seen W a)))).2 c'
  obtain ⟨i1, e1⟩ := form fun i j => 2 * (c' i * c' j * (exp (seen Wᗮ a i j) * grow (seen W a i j)))
  refine le_trans ?_ (e1.symm.trans_le (integral_mono i1 (int _) fun ω => ?_))
  · rw [norm_diff_sum, mul_left_comm, ← sub_nonneg]
    refine (mul_nonneg zero_le_two k1).trans_eq ?_
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← seen_add W a i j, exp_add]
    linear_combination (-2 * lam * c' i * c' j * exp (seen Wᗮ a i j)) * mul_grow (seen W a i j)
  · have k2 := ((pos_seen Wᗮ a).exp.mul (pos_rest (pos_seen W a) (pos_seen (U ω) a) (pos_less (hle ω) a))).2 c'
    simp only [norm_diff_sum]
    rw [← sub_nonneg]
    refine (mul_nonneg zero_le_two k2).trans_eq ?_
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [eq_sub_of_add_eq (seen_add (U ω) a i j), ← seen_add W a i j, add_sub_assoc, exp_add, exp_add]
    ring

end LowerBounds.Reject.Rests.TurnGap
