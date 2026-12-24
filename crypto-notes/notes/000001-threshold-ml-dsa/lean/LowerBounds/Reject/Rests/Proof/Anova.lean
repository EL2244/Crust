import LowerBounds.Reject.Rests.Proof.AnovaRows
import LowerBounds.Reject.Rests.Proof.AnovaCount
/-! # A covariance against resampling of single rows

On exponentials, the product of two functions that share the rows in `A` splits into positive kernels, one for each subset
of `A`. -/
noncomputable section
namespace LowerBounds.Reject.Rests.Anova
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Masked LowerBounds.Reject.Masked.Gap TurnGap
open scoped ENNReal NNReal InnerProductSpace

variable {T : ℕ} {σ : Type} [Fintype σ]

/-- The mean product of two functions whose arguments share the rows in `A`. -/
def shared (A : Finset (Fin T)) (F G : Lp ℝ 2 (normal (Fin T × σ))) : ℝ := ⟪atFirst F, atMix (rows σ Aᶜ) G⟫_ℝ

theorem continuous_shared {X : Type} [TopologicalSpace X] (A : Finset (Fin T)) {F G : X → Lp ℝ 2 (normal (Fin T × σ))}
    (hF : Continuous F) (hG : Continuous G) : Continuous fun x => shared A (F x) (G x) :=
  (atFirst.continuous.comp hF).inner ((atMix _).continuous.comp hG)

/-- The kernel of the rows in `B`. -/
def kern (B : Finset (Fin T)) (a b : Euc (Fin T × σ)) : ℝ := ∏ h ∈ B, (exp ⟪row h a, row h b⟫_ℝ - 1)

theorem pos_kern {ι : Type} [Fintype ι] (B : Finset (Fin T)) (a : ι → Euc (Fin T × σ)) : Pos fun i j => kern B (a i) (a j) := by
  induction B using Finset.induction_on with
  | empty => exact pos_one.congr fun _ _ => prod_empty
  | insert h B hB ih =>
    have p := pos_seen ⊤ fun i => row h (a i)
    refine ((p.mul (pos_grow p)).mul ih).congr fun i j => ?_
    rw [kern, prod_insert hB, mul_grow]
    simp only [seen, kern, Submodule.starProjection_eq_self_iff.2 Submodule.mem_top]

/-- The form of that kernel on two combinations of exponentials. -/
def form {ι κ : Type} [Fintype ι] [Fintype κ] (B : Finset (Fin T)) (c : ι → ℝ) (a : ι → Euc (Fin T × σ)) (c' : κ → ℝ)
    (b : κ → Euc (Fin T × σ)) : ℝ :=
  ∑ i, ∑ j, c i * exp (‖a i‖ ^ 2 / 2) * (c' j * exp (‖b j‖ ^ 2 / 2)) * kern B (a i) (b j)

theorem shared_sum {ι κ : Type} [Fintype ι] [Fintype κ] (A : Finset (Fin T)) (c : ι → ℝ) (a : ι → Euc (Fin T × σ)) (c' : κ → ℝ)
    (b : κ → Euc (Fin T × σ)) :
    shared A (∑ i, c i • expLp (a i)) (∑ j, c' j • expLp (b j)) = ∑ B ∈ A.powerset, form B c a c' b := by
  simp only [shared, form, map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, inner_cross,
    proj_perp, inner_keep, exp_sum]
  rw [sum_comm, sum_comm (s := A.powerset)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := A.powerset)]
  refine sum_congr rfl fun j _ => ?_
  simp only [kern]
  rw [← mul_sum, ← prod_one_add]
  simp only [add_sub_cancel]
  ring

theorem form_le {ι κ : Type} [Fintype ι] [Fintype κ] {B : Finset (Fin T)} (hB : B.Nonempty) (c : ι → ℝ)
    (a : ι → Euc (Fin T × σ)) (c' : κ → ℝ) (b : κ → Euc (Fin T × σ)) (t : ℝ) :
    2 * t * form B c a c' b ≤ t ^ 2 * (form B c a c a / #B) + #B * form B c' b c' b := by
  have hr : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have p := pos_kern B (Sum.elim a b)
  have h := p.2 (Sum.elim (fun i => t * (c i * exp (‖a i‖ ^ 2 / 2))) fun j => -#B * (c' j * exp (‖b j‖ ^ 2 / 2)))
  have s : ∀ i j, kern B (b j) (a i) = kern B (a i) (b j) := fun i j => p.1 (Sum.inr j) (Sum.inl i)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_add_distrib, s] at h
  rw [sum_comm (f := fun j i => _ * _ * kern B (a i) (b j))] at h
  have : 0 ≤ t ^ 2 * form B c a c a - 2 * t * #B * form B c a c' b + #B ^ 2 * form B c' b c' b := by
    refine h.trans_eq ?_
    rw [show ∀ x y z : ℝ, t ^ 2 * x - 2 * t * #B * y + #B ^ 2 * z =
      t ^ 2 * x + -(t * #B) * y + (-(t * #B) * y + #B ^ 2 * z) from fun _ _ _ => by ring]
    simp only [form, mul_sum]
    congr 1 <;> congr 1 <;> exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  refine le_of_mul_le_mul_left ?_ hr
  rw [mul_add, mul_left_comm _ (t ^ 2), mul_div_cancel₀ _ hr.ne']
  linarith

theorem cov_Lp (t : ℝ) (F G : Lp ℝ 2 (normal (Fin T × σ))) : 2 * t * (shared univ F G - shared ∅ F G) ≤
    t ^ 2 * ∑ k ∈ Icc 1 T, 1 / (k : ℝ) * ((∑ A ∈ powersetCard k univ, (shared A F F - shared ∅ F F)) / T.choose k) +
      ∑ h, (shared univ G G - shared {h}ᶜ G G) := by
  have i := continuous_id (X := Lp ℝ 2 (normal (Fin T × σ)))
  refine of_span (p := fun F => 2 * t * (shared univ F G - shared ∅ F G) ≤
    t ^ 2 * ∑ k ∈ Icc 1 T, 1 / (k : ℝ) * ((∑ A ∈ powersetCard k univ, (shared A F F - shared ∅ F F)) / T.choose k) +
      ∑ h, (shared univ G G - shared {h}ᶜ G G)) (isClosed_le
    (continuous_const.mul ((continuous_shared _ i continuous_const).sub (continuous_shared _ i continuous_const)))
    ((continuous_const.mul (continuous_finsetSum _ fun k _ => continuous_const.mul ((continuous_finsetSum _ fun A _ =>
      (continuous_shared _ i i).sub (continuous_shared _ i i)).div_const _))).add continuous_const)) (fun n c a => ?_) F
  generalize hF : ∑ i, c i • expLp (a i) = F
  refine of_span (p := fun G => 2 * t * (shared univ F G - shared ∅ F G) ≤
    t ^ 2 * ∑ k ∈ Icc 1 T, 1 / (k : ℝ) * ((∑ A ∈ powersetCard k univ, (shared A F F - shared ∅ F F)) / T.choose k) +
      ∑ h, (shared univ G G - shared {h}ᶜ G G)) (isClosed_le
    (continuous_const.mul ((continuous_shared _ continuous_const i).sub (continuous_shared _ continuous_const i)))
    (continuous_const.add (continuous_finsetSum _ fun h _ =>
      (continuous_shared _ i i).sub (continuous_shared _ i i)))) (fun m c' b => ?_) G
  subst hF
  simp only [shared_sum]
  exact parts fun B hB => form_le hB c a c' b t

theorem shared_toLp (A : Finset (Fin T)) {f g : Euc (Fin T × σ) → ℝ} (hf : MemLp f 2 (normal _)) (hg : MemLp g 2 (normal _)) :
    shared A hf.toLp hg.toLp = ∫ p, f p.1 * g (mix (rows σ Aᶜ) p.1 p.2) ∂(normal _).prod (normal _) := by
  rw [shared, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [atFirst_toLp hf, atMix_toLp (rows σ Aᶜ) hg] with p h1 h2
  simp only [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]

theorem shared_univ {f g : Euc (Fin T × σ) → ℝ} (hf : MemLp f 2 (normal _)) (hg : MemLp g 2 (normal _)) :
    shared univ hf.toLp hg.toLp = ∫ z, f z * g z ∂normal _ := by
  simp only [shared_toLp, mix_none]
  simpa using integral_prod_mul (μ := normal (Fin T × σ)) (ν := normal (Fin T × σ)) (fun z => f z * g z) fun _ => (1 : ℝ)

theorem shared_empty {f g : Euc (Fin T × σ) → ℝ} (hf : MemLp f 2 (normal _)) (hg : MemLp g 2 (normal _)) :
    shared ∅ hf.toLp hg.toLp = (∫ z, f z ∂normal _) * ∫ z, g z ∂normal _ := by
  simp only [shared_toLp, mix_all]
  exact integral_prod_mul f g

theorem shared_single (h : Fin T) {g : Euc (Fin T × σ) → ℝ} (hm : Measurable g) (hg : MemLp g 2 (normal _)) :
    moved (rows σ {h}) g = ENNReal.ofReal (2 * (shared univ hg.toLp hg.toLp - shared {h}ᶜ hg.toLp hg.toLp)) ∧
      0 ≤ shared univ hg.toLp hg.toLp - shared {h}ᶜ hg.toLp hg.toLp := by
  have e : ‖diff (rows σ {h}) hg.toLp‖ ^ 2 = 2 * (shared univ hg.toLp hg.toLp - shared {h}ᶜ hg.toLp hg.toLp) := by
    have e1 : shared univ hg.toLp hg.toLp = ‖hg.toLp‖ ^ 2 := by
      rw [shared_univ, ← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (hg.coeFn_toLp.mono fun z hz => ?_)
      simp only [hz, RCLike.inner_apply, conj_trivial]
    rw [diff_apply, norm_sub_sq_real, LinearIsometry.norm_map, LinearIsometry.norm_map, e1, shared, compl_compl]
    ring
  exact ⟨by rw [moved, lintegral_diff _ hm hg, e], by nlinarith [sq_nonneg ‖diff (rows σ {h}) hg.toLp‖]⟩

end LowerBounds.Reject.Rests.Anova
