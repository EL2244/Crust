import Ml87.Pingo.Proof.Base.Coin.Lack
import Ml87.Pingo.Proof.Base.Relation.Main
import Ml87.Pingo.Proof.Base.Scores.Attempt
import Ml87.Pingo.Proof.Base.Scores.Ends
import Ml87.Pingo.Statement.Base.Cheaters
-- A copy of `Pingo.Scores.Proof.Cheaters`, cut to what is used here.
/-! # The cheaters' extreme scores, and the mean mass of the lack -/
noncomputable section
namespace Pingo.Scores.Proof
open MeasureTheory Finset Classical Glaze JointTest JointTest.Proof Pingo.Coin
open Pingo.Relation
open Common hiding Vec
open scoped ENNReal RealInnerProductSpace
variable {J T : Type} [Fintype J] [MeasurableSpace T] {τ : Measure T} {rot : T → Vec 257 ≃ₗᵢ[ℝ] Vec 257}

instance : IsProbabilityMeasure free := haveI := projLaw_prob 256 1; by unfold free; infer_instance

theorem norm_unit (v : Vec 257) : ‖unit v‖ = 1 := by
  rw [Relation.unit]
  split_ifs with h
  · simp
  · exact norm_smul_inv_norm h

/-- The shell and the cosine of one cheater. -/
def pair (rot : T → Vec 257 ≃ₗᵢ[ℝ] Vec 257) (r : Row) (c : Fin 256 → ℤ) (x : Early) (t : T × ℤ) : ℕ × ℝ :=
  (x.top t.2, x.omega r c (rot t.1))

theorem preserving_swap {X Y Z U : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace U]
    {μ : Measure X} {ν : Measure Y} {μ' : Measure Z} {ν' : Measure U} [SFinite μ] [SFinite ν] {f : X → Z} {g : Y → U}
    (hf : MeasurePreserving f μ μ') (hg : MeasurePreserving g ν ν') :
    MeasurePreserving (fun t : X × Y => (g t.2, f t.1)) (μ.prod ν) (ν'.prod μ') :=
  (hg.prod hf).comp Measure.measurePreserving_swap

theorem preserving_unit (h : Exact T τ rot) (u : ℤ) {k a : Vec 257} (hk : ‖k‖ = 1) (ha : ‖a‖ = 1) :
    MeasurePreserving (fun t : T × ℤ => (shell (rank u t.2), -⟪k, rot t.1 a⟫)) (τ.prod shift.toMeasure) free := by
  obtain ⟨_, hH, hm⟩ := h
  have b : MeasurePreserving (shell ∘ rank u) shift.toMeasure (shift.map shell).toMeasure :=
    ⟨Measurable.of_discrete, by rw [PMF.toMeasure_map _ _ Measurable.of_discrete, ← PMF.map_comp, map_rank]⟩
  exact preserving_swap (preserving_cosine (n := 256) hH hm hk ha) b

theorem preserving_pair (h : Exact T τ rot) (r : Row) (c : Fin 256 → ℤ) (x : Early) :
    MeasurePreserving (pair rot r c x) (τ.prod shift.toMeasure) free :=
  preserving_unit h (x.leaf .u) (norm_unit _) (norm_unit _)

theorem preserving_pairs (h : Exact T τ rot) (r : Row) (c : Fin 256 → ℤ) (x : J → Early) :
    MeasurePreserving (fun (t : J → T × ℤ) j => pair rot r c (x j) (t j)) (Measure.pi fun _ => τ.prod shift.toMeasure)
      (Measure.pi fun _ => free) :=
  haveI := h.1
  measurePreserving_pi _ _ fun j => preserving_pair h r c (x j)

/-- `m̄⁺` and `m̄⁻` of one cheater, from its shell and cosine. -/
def high (r : Row) (y : ℕ × ℝ) : ℤ := upper (dev r) (mu r) stretch (reach 257 y.1) y.2
def low' (r : Row) (y : ℕ × ℝ) : ℤ := lower (dev r) (mu r) stretch (reach 257 y.1) y.2

theorem measurable_reach : Measurable fun y : ℕ × ℝ => reach 257 y.1 := (Measurable.of_discrete (f := reach 257)).comp measurable_fst
theorem measurable_high (r : Row) : Measurable (high r) := by
  have := measurable_reach
  unfold high upper; exact Measurable.floor (by fun_prop)
theorem measurable_low' (r : Row) : Measurable (low' r) := by
  have := measurable_reach
  unfold low' lower; exact (Measurable.floor (by fun_prop)).neg

theorem mean_sum_mix {f : ℕ × ℝ → ℤ} (hf : Measurable f) (F : ℤ → ℝ≥0∞) :
    mean ((indep fun _ : J => mix free fun y => pure (f y)).map fun m => ∑ j, m j) F =
      ∫⁻ y, F (∑ j, f (y j)) ∂Measure.pi fun _ : J => free := by
  rw [mean_map, indep_mix _ fun _ => measurable_pure hf, mean_mix _ (measurable_indep fun _ => measurable_pure hf)]
  simp only [indep_pure, mean_pure']

theorem mean_tops (r : Row) (F : ℤ → ℝ≥0∞) : mean (tops J r) F = ∫⁻ y, F (∑ j, high r (y j)) ∂Measure.pi fun _ : J => free :=
  mean_sum_mix (measurable_high r) F
theorem mean_bottoms (r : Row) (F : ℤ → ℝ≥0∞) :
    mean (bottoms J r) F = ∫⁻ y, F (∑ j, low' r (y j)) ∂Measure.pi fun _ : J => free := mean_sum_mix (measurable_low' r) F

theorem measurable_sum_high (r : Row) (F : ℤ → ℝ≥0∞) : Measurable fun y : J → ℕ × ℝ => F (∑ j, high r (y j)) :=
  (Measurable.of_discrete (f := F)).comp (Finset.measurable_sum _ fun j _ => (measurable_high r).comp (measurable_pi_apply j))
theorem measurable_sum_low' (r : Row) (F : ℤ → ℝ≥0∞) : Measurable fun y : J → ℕ × ℝ => F (∑ j, low' r (y j)) :=
  (Measurable.of_discrete (f := F)).comp (Finset.measurable_sum _ fun j _ => (measurable_low' r).comp (measurable_pi_apply j))

theorem dev_nonneg (r : Row) : 0 ≤ dev r := by have := delta_pos; unfold dev varpi; positivity

theorem plus_le (r : Row) (c : Fin 256 → ℤ) (x : Option Early) (t : T × ℤ) :
    plus r (reach 257) c (rot t.1) t.2 x ≤ high r (pair rot r c (x.getD ⟨0, 0⟩) t) ∧
      low' r (pair rot r c (x.getD ⟨0, 0⟩) t) ≤ minus r (reach 257) c (rot t.1) t.2 x := by
  rcases x with _ | x
  · exact ⟨bot_le, le_top⟩
  rw [plus, minus]
  split_ifs with p
  swap; · exact ⟨bot_le, le_top⟩
  have n : x.nu r c ≤ stretch := ((Relation.extremes r c).1 x p).2
  have := dev_nonneg r; have := reach_nonneg (n := 257) (by norm_num) (x.top t.2); have := delta_pos
  refine ⟨WithBot.coe_le_coe.2 (Int.floor_le_floor ?_), WithTop.coe_le_coe.2 (neg_le_neg (Int.floor_le_floor ?_))⟩ <;>
    simp only [pair, Option.getD_some] <;> gcongr <;> exact le_max_right _ _

/-- A function of both free totals, under tosses of at most `k` times the exact distribution. -/
theorem lintegral_free (h : Exact T τ rot) (r : Row) (c : Fin 256 → ℤ) (x : J → Early) {k : ℝ} {ν : J → Measure (T × ℤ)}
    [∀ j, IsProbabilityMeasure (ν j)] (hν : ∀ j, ν j ≤ ENNReal.ofReal k • τ.prod shift.toMeasure) (F G : ℤ → ℝ≥0∞) :
    ∫⁻ t, F (∑ j, high r (pair rot r c (x j) (t j))) + G (∑ j, low' r (pair rot r c (x j) (t j))) ∂Measure.pi ν ≤
      .ofReal k ^ Fintype.card J * (mean (tops J r) F + mean (bottoms J r) G) := by
  haveI := h.1
  refine (lintegral_mono' (pi_le hν) le_rfl).trans_eq ?_
  rw [lintegral_smul_measure, smul_eq_mul, mean_tops, mean_bottoms,
    ← lintegral_add_left (measurable_sum_high r F),
    ← (preserving_pairs h r c x).lintegral_comp ((measurable_sum_high r F).fun_add (measurable_sum_low' r G))]

theorem lack_le (r : Row) (p : PMF ℤ) {a b a' b' : ℤ} (ha : a ≤ a') (hb : b' ≤ b) :
    ∑' v, r.lack p a b v ≤ .ofReal (1 + eps) * (r.deltaPlus p a' + r.deltaMinus p b') :=
  ((Coin.Proof.lack r p).1 a b).2.1.trans
    (mul_le_mul_right (add_le_add ((Coin.Proof.lack r p).2.1 ha) ((Coin.Proof.lack r p).2.2 hb)) _)

theorem upper_le {r : Row} (hr : Tuned r) (l : ℕ) {ω : ℝ} (h : ω ≤ 1) :
    upper (dev r) (mu r) stretch (reach 257 l) ω * delta ≤ 4.1 := by
  have d := delta_pos; have d1 := delta_mem.2; have b0 := dev_nonneg r; have b1 := hr.deviation
  have q0 := reach_nonneg (n := 257) (by norm_num) l; have q1 := reach_le l
  have m : max ω 0 ≤ 1 := max_le h zero_le_one
  have a : stretch * dev r * reach 257 l * max ω 0 ≤ stretch * dev r * 24.018 * 1 := by
    have : 0 ≤ stretch := by unfold stretch; norm_num
    gcongr
  refine ((le_div_iff₀ d).1 (Int.floor_le _)).trans ?_
  unfold mu; unfold stretch at a ⊢
  nlinarith [sq_nonneg (dev r)]

theorem support_topLaw {r : Row} (hr : Tuned r) : ∀ m ∈ (topLaw r).support, m * delta ≤ 4.1 := fun m hm => by
  by_contra c
  refine hm ?_
  haveI := projLaw_prob 256 1
  rw [show topLaw r m = _ from mix_apply _ (measurable_pure (measurable_high r)) m, ← lintegral_zero (μ := free)]
  refine lintegral_congr_ae ((measurePreserving_snd.quasiMeasurePreserving.ae (projLaw_ae_bound 256 1 zero_le_one)).mono
    fun y hy => PMF.pure_apply_of_ne _ _ fun e => c (e ▸ upper_le hr y.1 (le_of_abs_le hy)))

theorem mean_exp_total (H : Type) [Fintype H] (B : ℝ) : mean (honestTotal H B) (fun n => .ofReal (Real.exp (delta * n))) = 1 := by
  rw [honestTotal, mean_map]
  simp only [Int.cast_sum, mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  rw [mean_indep_prod (fun _ => pi1 B) fun _ n => .ofReal (Real.exp (delta * n))]
  simp only [mean_pi1, prod_const_one]

theorem deltaPlus_le (r : Row) (H : Type) [Fintype H] (B : ℝ) {m : ℤ} {x : ℝ} (h : m * delta ≤ x) :
    r.deltaPlus (honestTotal H B) m ≤ .ofReal (Real.exp x) := by
  rw [← mul_one (ENNReal.ofReal _), ← mean_exp_total H B, ← mean_mul]
  refine mean_mono _ fun n _ => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, Coin.Proof.rho_eq_exp, ← Real.rpow_intCast, ← Real.exp_mul]
  refine ENNReal.ofReal_le_ofReal ((sub_le_self _ zero_le_one).trans (Real.exp_le_exp.2 ?_))
  have : 0 ≤ (r.v0 : ℝ) * delta := mul_nonneg r.v0.cast_nonneg delta_pos.le
  push_cast; nlinarith

theorem deltaMinus_le (r : Row) (p : PMF ℤ) (m : ℤ) : r.deltaMinus p m ≤ 1 := mean_le_one _ fun n =>
  ENNReal.ofReal_le_one.2 ((sub_le_self _ (zpow_pos Coin.Proof.rho_pos _).le).trans (pow_le_one₀ (by norm_num) (by norm_num)))

theorem lackMean_ne_top {r : Row} (hr : Tuned r) (H : Type) [Fintype H] (B : ℝ) : lackMean J r (honestTotal H B) ≠ ⊤ := by
  refine ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := Real.exp (∑ _j : J, 4.1))) ?_,
    mean_ne_top _ (deltaMinus_le r _)⟩
  rw [tops, mean_map]
  refine mean_le _ fun m hm => deltaPlus_le r H B ?_
  rw [Int.cast_sum, sum_mul]
  refine sum_le_sum fun j _ => support_topLaw hr _ fun z => hm ?_
  rw [indep_apply]; exact prod_eq_zero (mem_univ j) z

theorem factor_le {f : ℕ} (hf : f ≤ 16) : (1 + eps) * (1 + (2 : ℝ) ^ (-21.5 : ℝ)) ^ f ≤ 1 + 1 / 10 ^ 5 := by
  have a : (2 : ℝ) ^ (-21.5 : ℝ) ≤ 2⁻¹ ^ 21 := Glaze.Proof.two_rpow_le 21 (by norm_num)
  have b := eps_mem.2; have := Coin.Proof.eps_pos
  calc _ ≤ (1 + 2⁻¹ ^ 42) * (1 + (2⁻¹ : ℝ) ^ 21) ^ 16 := by
        gcongr
        exact (pow_le_pow_left₀ (by positivity) (add_le_add_right a 1) f).trans (pow_le_pow_right₀ (by norm_num) hf)
    _ ≤ _ := by norm_num

end Pingo.Scores.Proof
