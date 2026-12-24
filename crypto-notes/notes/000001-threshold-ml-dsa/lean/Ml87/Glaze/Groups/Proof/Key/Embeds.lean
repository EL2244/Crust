import Ml87.Glaze.Centred.Game.Proof.Continuous
import Ml87.Glaze.Groups.Proof.Key.Hides
/-! # The embedding -/
noncomputable section
namespace Glaze.Game.Joined.Groups
open Common hiding Vec
open Common.Gauss Common.Subgaussian Common.KeyOnly JointTest JointTest.Proof MeasureTheory ProbabilityTheory Real Classical Function NormalForm
open Finset hiding image pi
open scoped ENNReal
variable {ρ : Row} (U : PieceSet ρ)

/-! ## One place -/
theorem rounded_eq (k : Place) : rounded U (wd ρ k) = rounds (var U k) (pooled U (wd ρ k) 4) (pooled U (wd ρ k) 4 - wd ρ k ^ 2) := rfl
theorem measurable_rounded (k : Place) (n) : Measurable (rounded U (wd ρ k) · n) := by rw [rounded_eq]; exact measurable_rounds _ _ _ n
/-- The values of the reduction at one place, from the sample `y`. -/
def cell (k : Place) (y : ℝ) : PMF (Cell U) := oneMade ρ.m (ownOf U) (rounded U (wd ρ k) y)
theorem measurable_cell (k : Place) (z : Cell U) : Measurable (cell U k · z) := by
  simp only [cell, oneMade, PMF.bind_apply]
  exact Measurable.tsum fun n => (measurable_rounded U k n).mul_const _
theorem mix_cell (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : Place) (z : Cell U) : ∫⁻ y, cell U k y z ∂μ = oneMade ρ.m (ownOf U) (mix μ (rounded U (wd ρ k))) z :=
  (mean_mix μ (measurable_rounded U k) fun n => ((drawn ρ.m fun i => n (ownOf U i)).map (closing n)) z).symm
variable {U}
/-- An integer added to the sample is added to the hidden value alone. -/
theorem cell_add (c : ρ.Class) (k : Place) (y : ℝ) (t : ℤ) : cell U k (y + t) = (cell U k y).map fun z => (z.1, z.2 + t) := by
  have a : rounded U (wd ρ k) (y + t) = (rounded U (wd ρ k) y).map (· + fun _ => 32 * t) := PMF.ext fun n => by
    rw [rounded_eq, rounds_add]; exact (map_equiv_apply _ (Equiv.addRight fun _ => 32 * t) n).symm
  have m : (ρ.m : ℝ) ≠ 0 := (Nat.cast_pos.2 (m_pos ρ)).ne'
  simp only [cell, oneMade, a, drawn, PMF.bind_map, PMF.map_bind, PMF.map_comp, comp_def]
  refine congrArg _ (funext fun n => congrArg _ (funext fun r => ?_))
  rw [show (32 * ρ.m : ℝ)⁻¹ * (∑ i, ((n + fun _ => 32 * t : Inner U → ℤ) (ownOf U i) - r i) : ℤ) = (32 * ρ.m : ℝ)⁻¹ * (∑ i, (n (ownOf U i) - r i) : ℤ) + t by
    simp only [Pi.add_apply, add_sub_right_comm, sum_add_distrib, sum_const, card_univ, card_out c, nsmul_eq_mul]; push_cast; field_simp,
    ← gauss_map_add (by positivity), PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun s => Prod.ext (Prod.ext (funext fun x => by simp only [closing, comp_apply, Pi.add_apply]; ring) rfl) rfl)
theorem cell_near (c : ρ.Class) (k : Place) : let p := oneMade ρ.m (ownOf U) (mix (gaussianReal 0 ((wd ρ k : ℝ) ^ 2).toNNReal) (rounded U (wd ρ k)))
    RatioLe (.ofReal (band ^ (ρ.inner + ρ.m))) (oneTrue ρ.m (ownOf U) (var U k)) p ∧ RatioLe (.ofReal (band ^ (ρ.inner + ρ.m))) p (oneTrue ρ.m (ownOf U) (var U k)) := by
  intro p
  rw [pow_add, ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans one_le_band) _), ← (windows ρ c).2.2.2 U]
  exact one_near (m_pos ρ) (card_out c) (rounds_near (var_gt c k) (sq_nonneg _) (sub_nonneg.2 (pooled_mem c (wd_mem k)).1) (add_sub_cancel ..)
    (inv_mul_cancel₀ (precision_pos c (wd_mem k)).ne'))

/-! ## All places -/
variable (U)
theorem reading_eq (b : RealPair) : reading U b = (pi fun k => rounded U (wd ρ k) (Sum.elim b.1 b.2 k)).map turn := by
  rw [pi_sum, PMF.map_bind]
  simp only [pi_eq_each, PMF.map_comp]; rfl
theorem measurable_place (k : Place) : Measurable fun b : RealPair => Sum.elim b.1 b.2 k := by
  cases k
  exacts [(measurable_pi_apply _).comp measurable_fst, (measurable_pi_apply _).comp measurable_snd]
theorem measurable_reading (n : Inner U → Pair) : Measurable (reading U · n) := by
  let E : (Place → Inner U → ℤ) ≃ (Inner U → Pair) := ⟨turn, fun f k x => cf (f x) k, fun g => funext₂ fun k x => cf_turn g x k, fun f => funext fun x => rfl⟩
  have e (b) : reading U b n = ∏ k, rounded U (wd ρ k) (Sum.elim b.1 b.2 k) (E.symm n k) := by
    rw [reading_eq, ← pi_apply]; exact map_equiv_apply _ E n
  simp only [e]
  exact Finset.measurable_prod _ fun k _ => (measurable_rounded U k _).comp (measurable_place k)
def cells (e : RealPair) : PMF (Place → Cell U) := pi fun k => cell U k (Sum.elim e.1 e.2 k)
theorem measurable_cells (z) : Measurable (cells U · z) := by
  simp only [cells, pi_apply]; exact Finset.measurable_prod _ fun k _ => (measurable_cell U k _).comp (measurable_place k)
/-- The values of a true deal and of the reduction. -/
def trueCells : PMF (Place → Cell U) := pi fun k => oneTrue ρ.m (ownOf U) (var U k)
def madeCells : PMF (Place → Cell U) := pi fun k => oneMade ρ.m (ownOf U) (mix (gaussianReal 0 ((wd ρ k : ℝ) ^ 2).toNNReal) (rounded U (wd ρ k)))
instance (n a) : IsProbabilityMeasure (Common.normal n a) := by unfold Common.normal; infer_instance
theorem mix_cells : mix ((Common.normal 7 ρ.width.1).prod (Common.normal 8 ρ.width.2)) (cells U) = madeCells U := PMF.ext fun z => by
  have m {n : ℕ} (f : Fin n → Place) : Measurable fun y : Fin n → ℝ => ∏ i, cell U (f i) (y i) (z (f i)) :=
    Finset.measurable_prod _ fun i _ => (measurable_cell U _ _).comp (measurable_pi_apply i)
  rw [mix_apply _ (measurable_cells U), madeCells, pi_apply]
  simp only [← mix_cell, cells, pi_apply, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [lintegral_prod_mul (m _).aemeasurable (m _).aemeasurable, Common.normal, Common.normal, lintegral_all _ fun i => measurable_cell U _ _,
    lintegral_all _ fun i => measurable_cell U _ _]; rfl
variable {U}
theorem cells_near (c : ρ.Class) : RatioLe (.ofReal (exp (loss ρ))) (trueCells U) (madeCells U) ∧ RatioLe (.ofReal (exp (loss ρ))) (madeCells U) (trueCells U) := by
  have k : ∏ _ : Place, ENNReal.ofReal (band ^ (ρ.inner + ρ.m)) ≤ .ofReal (exp (loss ρ)) := by
    rw [prod_const, ← ENNReal.ofReal_pow (pow_nonneg (zero_le_one.trans one_le_band) _), ← pow_mul,
      show loss ρ = (256 * 15 * (ρ.inner + 2 * ρ.m) : ℕ) * iota by rw [loss]; push_cast; ring, exp_iota]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ one_le_band (by simp only [card_univ, Fintype.card_sum, Fintype.card_fin]; omega))
  refine ⟨fun z => le_trans ?_ (mul_le_mul_left k _), fun z => le_trans ?_ (mul_le_mul_left k _)⟩ <;>
    simp only [trueCells, madeCells, pi_apply, ← prod_mul_distrib] <;> refine prod_le_prod' fun k _ => ?_
  exacts [(cell_near c k).1 _, (cell_near c k).2 _]
theorem loss_small (c : ρ.Class) : exp (loss ρ) ≤ 1 + 2⁻¹ ^ 14 := by
  have m := c.sizes.2.2.2.2.2
  have n : ρ.inner ≤ 9 * (512 * 9) := (sum_le_card_nsmul _ _ (512 * 9) fun z hz => Nat.mul_le_mul ((Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right two_pos m))
    ((windows_le (mem_Icc.1 hz).2).trans m)).trans (by rw [Nat.card_Icc, smul_eq_mul]; omega)
  have n' : (ρ.inner + 2 * ρ.m : ℝ) ≤ 50000 := by exact_mod_cast (by omega : ρ.inner + 2 * ρ.m ≤ 50000)
  have l : loss ρ ≤ 2⁻¹ ^ 20 := (mul_le_mul (mul_le_mul_of_nonneg_left n' (by norm_num)) iota_mem.2 iota_mem.1 (by norm_num)).trans (by norm_num)
  exact (exp_le_exp.2 l).trans ((exp_bound_div_one_sub_of_interval (by positivity) (by norm_num)).trans (by norm_num))

/-! ## The game -/
variable (G : Deal ρ → Rho × Mat → Common.Vec 8 Fq → P Prop)
/-- The chance of the game on the values `z`, with `τ` added to the image. -/
def played (A : Mat) (τ : Common.Vec 8 Fq) (z : Place → Cell U) : ℝ≥0∞ := mean (deal ρ) fun d => mean (Common.unif Rho) fun r =>
  passes (G (patch z (seen U d)).1 (r, A) (image A (patch z (seen U d)).2 + τ))
theorem played_le (A τ) (z : Place → Cell U) : played G A τ z ≤ 1 := mean_le_one _ fun _ => mean_le_one _ fun _ => passes_le _
theorem passes_embed (a : Square × Mat) (n : Inner U → Pair) : passes (embed U G a n) = ind (Injective a.1.app) *
    mean (opened U n) fun o => mean (Common.unif Rho) fun r => passes (G o.1 (r, cancelling a) (image (cancelling a) o.2)) := by
  by_cases h : Injective a.1.app
  · rw [ind_pos h, one_mul]; exact congrArg passes (if_pos h)
  · rw [ind_neg h, zero_mul]; exact (congrArg passes (if_neg h)).trans (PMF.pure_apply_of_ne _ _ (by simp))
theorem mean_noisy (c : ρ.Class) (A : Mat) (u : Common.Vec 7 Fq × Common.Vec 8 Fq) (e : RealPair) :
    (mean (reading U (noisy u.1 e.1, noisy u.2 e.2)) fun n => mean (opened U n) fun o => mean (Common.unif Rho) fun r => passes (G o.1 (r, A) (image A o.2))) =
      mean (cells U e) (played G A (A.app u.1 + u.2)) := by
  have lift {n : ℕ} (v : Common.Vec n Fq) (x : Common.Vec n ℝ) : ∃ t : Common.Vec n ℤ, modq t = v ∧ ∀ i, noisy v x i = x i + t i :=
    ⟨fun i => (v i).val - q * ⌊((v i).val + x i) / q⌋, funext fun i => by
      simp only [modq, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, sub_zero, ZMod.natCast_zmod_val], fun i => by
      rw [noisy, Int.fract, mul_sub (q : ℝ), mul_div_cancel₀ _ (by norm_num [q])]; push_cast; ring⟩
  obtain ⟨t₁, a₁, b₁⟩ := lift u.1 e.1; obtain ⟨t₂, a₂, b₂⟩ := lift u.2 e.2
  have moved (k : Place) : cell U k (Sum.elim (noisy u.1 e.1) (noisy u.2 e.2) k) = (cell U k (Sum.elim e.1 e.2 k)).map fun z => (z.1, z.2 + cf (t₁, t₂) k) := by
    rw [← cell_add c]; cases k
    exacts [congrArg _ (b₁ _), congrArg _ (b₂ _)]
  rw [reading_eq, mean_map]
  simp only [mean_opened]
  rw [← mean_bind, ← pi_bind _ fun _ n => (drawn ρ.m fun i => n (ownOf U i)).map (closing n)]
  refine (congrArg (mean · _) (congrArg pi (funext moved))).trans ?_
  rw [pi_map, mean_map]
  refine congrArg _ (funext fun z => congrArg _ (funext fun d => congrArg _ (funext fun r => congrArg (fun t => passes (G _ _ t)) ?_)))
  rw [← a₁, ← a₂]
  exact (congrArg _ (pair_ext fun k => by simp only [patch, cf_add, cf_of])).trans (image_add A _ (t₁, t₂))
theorem after {β : Type} (k : RealPair → PMF β) {n : β} (h : Measurable (k · n)) {f g} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun e : RealPair => k (f e.1, g e.2) n := h.comp (hf.prodMap hg)
theorem mean_blurred (c : ρ.Class) (a : Square × Mat) (u : Common.Vec 7 Fq × Common.Vec 8 Fq) :
    mean (blurred (ρ.width.1, ρ.width.2) (reading U) u) (fun n => passes (embed U G a n)) =
      ind (Injective a.1.app) * mean (madeCells U) (played G (cancelling a) ((cancelling a).app u.1 + u.2)) := by
  simp only [passes_embed, mean_mul]
  have m (n) : Measurable fun e : RealPair => reading U (noisy u.1 e.1, noisy u.2 e.2) n := after (reading U) (measurable_reading U n) (measurable_noisy u.1) (measurable_noisy u.2)
  rw [blurred, mean_mix _ m, ← mix_cells, mean_mix _ (measurable_cells U)]
  simp only [mean_noisy G c]
/-- The game on the image, and on a uniform vector. -/
def onImage (p : PMF (Place → Cell U)) : ℝ≥0∞ := mean (Common.unif Mat) fun A => mean p (played G A 0)
def onUniform (p : PMF (Place → Cell U)) : ℝ≥0∞ := mean (Common.unif Mat) fun A => mean p fun z => mean (Common.unif _) fun τ => played G A τ z
theorem advantage_eq (c : ρ.Class) : advantage U G = regular.toReal * |(onImage G (madeCells U)).toReal - (onUniform G (madeCells U)).toReal| := by
  unfold Groups.advantage continuousMlwe
  rw [← abs_of_nonneg (ENNReal.toReal_nonneg (a := regular)), ← abs_mul, mul_sub, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul, onImage, onUniform, ← mean_cancelling, ← mean_cancelling]
  simp only [pr_eq, passes_sample, mean_blurred G c, mean_mul]
  refine congrArg _ (congrArg₂ (·.toReal - ·.toReal) (mean_congr _ fun a _ => ?_) (mean_congr _ fun a _ => congrArg _ ?_))
  · by_cases h : Injective a.1.app
    · simp only [cancels a h, neg_add_cancel, mean_const]
    · simp only [ind_neg h, zero_mul]
  · rw [mean_unif_prod]
    exact ((mean_congr _ fun u _ => mean_unif_equiv (.addLeft ((cancelling a).app u)) fun t => mean (madeCells U) (played G (cancelling a) t)).trans (mean_const ..)).trans (mean_comm ..)
theorem real_eq (c : ρ.Class) : Pr (do let a ← sample (Common.unif (Rho × Mat)); let d ← sample (deal ρ); G (seen U d) a (image a.2 (d.hidden U))) = (onImage G (trueCells U)).toReal := by
  rw [pr_eq, passes_sample, onImage, mean_unif_prod, mean_comm]
  refine congrArg _ (mean_congr _ fun A _ => ?_)
  simp only [passes_sample]
  rw [mean_comm, mean_shown c fun x => mean (Common.unif Rho) fun r => passes (G x.1 (r, A) (image A x.2))]
  refine mean_congr _ fun z _ => ?_
  simp only [played, add_zero]
theorem ideal_eq (c : ρ.Class) : Pr (do let a ← sample (Common.unif (Rho × Mat)); let d ← sample (deal ρ); G (seen U d) a (← sample (Common.unif _))) = (onUniform G (trueCells U)).toReal := by
  rw [pr_eq, passes_sample, onUniform, mean_unif_prod, mean_comm]
  refine congrArg _ (mean_congr _ fun A _ => ?_)
  simp only [passes_sample, played]
  refine (mean_comm ..).trans ((mean_shown c fun x => mean (Common.unif Rho) fun r => mean (Common.unif _) fun t => passes (G x.1 (r, A) t)).trans (mean_congr _ fun z _ => ?_))
  refine .trans (mean_congr _ fun d _ => ?_) (mean_comm ..)
  exact .trans (mean_congr _ fun r _ => (mean_unif_equiv (.addLeft (image A (patch z (seen U d)).2)) fun t => passes (G (patch z (seen U d)).1 (r, A) t)).symm) (mean_comm ..)
theorem carry {p p' : PMF (Place → Cell U)} {k : ℝ} (hk : 0 ≤ k) (h : RatioLe (.ofReal k) p p') {φ : Mat → (Place → Cell U) → ℝ≥0∞} (one : ∀ A z, φ A z ≤ 1) :
    (mean (Common.unif Mat) fun A => mean p (φ A)).toReal ≤ k * (mean (Common.unif Mat) fun A => mean p' (φ A)).toReal := by
  have le : (mean (Common.unif Mat) fun A => mean p' (φ A)) ≤ 1 := mean_le_one _ fun _ => mean_le_one _ (one _)
  rw [← ENNReal.toReal_ofReal hk, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top le)) ?_
  rw [← mean_mul]; exact mean_mono _ fun A _ => h.mean_le _

theorem embed_eq (a n) : embed U G a n = if Injective a.1.app then
    sample (opened U n) >>= fun o => sample (Common.unif Rho) >>= fun r => G o.1 (r, cancelling a) (image (cancelling a) o.2) else pure False := rfl
attribute [local irreducible] embed
theorem calls_embed (m : ℕ) (h : ∀ o a t, Law.Calls (fun _ => true) (G o a t) m) (a n) : Law.Calls (fun _ => true) (embed U G a n) m := by
  have draw {β : Type} (p : PMF β) (f : β → P Prop) (h : ∀ b, Law.Calls (fun _ => true) (f b) m) : Law.Calls (fun _ => true) (sample p >>= f) m := fun b _ => h b
  refine (Classical.em (Injective a.1.app)).elim (fun hi => ?_) fun hi => ?_
  · rw [embed_eq, if_pos hi]; exact draw _ _ fun o => draw _ _ fun r => h ..
  · rw [embed_eq, if_neg hi]; trivial

theorem embeds : Embeds := fun ρ c U G => by
  refine ⟨?_, measurable_reading U, calls_embed G⟩
  · have real : (onImage G (trueCells U)).toReal ≤ _ * (onImage G (madeCells U)).toReal := carry (exp_pos _).le (cells_near c).1 fun _ _ => played_le ..
    have ideal : (onUniform G (madeCells U)).toReal ≤ _ * (onUniform G (trueCells U)).toReal :=
      carry (exp_pos _).le (cells_near c).2 fun _ _ => mean_le_one _ fun _ => played_le ..
    rw [real_eq G c, ideal_eq G c, advantage_eq G c, mul_comm (1 + _), mul_assoc]
    refine real.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
    have gap := le_abs_self ((onImage G (madeCells U)).toReal - (onUniform G (madeCells U)).toReal)
    have block := mul_le_mul_of_nonneg_right regular_ge (abs_nonneg ((onImage G (madeCells U)).toReal - (onUniform G (madeCells U)).toReal))
    have small := mul_le_mul_of_nonneg_right (loss_small c) (ENNReal.toReal_nonneg (a := onUniform G (trueCells U)))
    have := abs_nonneg ((onImage G (madeCells U)).toReal - (onUniform G (madeCells U)).toReal)
    linarith

end Glaze.Game.Joined.Groups
