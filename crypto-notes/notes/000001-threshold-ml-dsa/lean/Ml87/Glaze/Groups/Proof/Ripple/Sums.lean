import Ml87.Glaze.Groups.Proof.Ripple.Defs
import Ml87.Glaze.Centred.Game.Proof.Premises.Tilt
-- A copy of `Ml87.Glaze.Joined.Proof.Ripple.Sums` for keys on small groups.
/-! # Terms of the comb and scores that read no key -/
noncomputable section
namespace Glaze.Game.Joined.Rip
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real Glaze.Game.Prem
open Finset hiding image
open scoped ENNReal Matrix
variable (L : Line) {ι : Type} [Fintype ι] {k : ℝ≥0∞}

variable {L} in
theorem terms_le {I : Set ℤ} {μ μ' : ℤ → ℝ≥0∞} (h : ∀ n, μ n ≤ k * μ' n) (v : ℤ) : terms L I μ v ≤ k * terms L I μ' v := by
  rw [terms, terms, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun K => ?_
  rw [mul_left_comm k, ← mean_mul _ k]
  exact mul_le_mul_right (mean_mono _ fun e _ => h _) _
theorem terms_mul (I : Set ℤ) (μ : ℤ → ℝ≥0∞) (c : ℝ≥0∞) (v : ℤ) : terms L I (fun n => c * μ n) v = c * terms L I μ v := by
  rw [terms, terms, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun K => by rw [mean_mul, mul_left_comm c]
theorem terms_add (I : Set ℤ) (μ μ' : ℤ → ℝ≥0∞) (v : ℤ) : terms L I (fun n => μ n + μ' n) v = terms L I μ v + terms L I μ' v := by
  simp only [terms, mean, mul_add, ENNReal.tsum_add]
theorem terms_tsum {β : Type} (I : Set ℤ) (μ : β → ℤ → ℝ≥0∞) (v : ℤ) : terms L I (fun n => ∑' b, μ b n) v = ∑' b, terms L I (μ b) v := by
  simp only [terms, mean, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm (α := β)]
  exact tsum_congr fun K => ENNReal.tsum_comm
theorem measurable_terms {X : Type} [MeasurableSpace X] (I : Set ℤ) {μ : X → ℤ → ℝ≥0∞} (h : ∀ n, Measurable fun x => μ x n) (v : ℤ) :
    Measurable fun x => terms L I (μ x) v :=
  Measurable.ennreal_tsum fun _ => (Measurable.ennreal_tsum fun _ => (h _).const_mul _).const_mul _
theorem terms_lintegral {X : Type} [MeasurableSpace X] (I : Set ℤ) (ν : Measure X) {μ : X → ℤ → ℝ≥0∞} (h : ∀ n, Measurable fun x => μ x n) (v : ℤ) :
    terms L I (fun n => ∫⁻ x, μ x n ∂ν) v = ∫⁻ x, terms L I (μ x) v ∂ν := by
  simp only [terms, mean]
  rw [lintegral_tsum fun K => ((Measurable.ennreal_tsum fun _ => (h _).const_mul _).const_mul _).aemeasurable]
  refine tsum_congr fun K => ?_
  rw [lintegral_const_mul _ (Measurable.ennreal_tsum fun _ => (h _).const_mul _), lintegral_tsum fun _ => ((h _).const_mul _).aemeasurable]
  simp only [lintegral_const_mul _ (h _)]
/-- The terms with one value of `K`. -/
def termAt (μ : ℤ → ℝ≥0∞) (v K : ℤ) : ℝ≥0∞ := 2 ^ (-(K + 1)) * mean L.tooth fun e => μ (v - K * (3 * 2 ^ 37) - e)
theorem terms_eq (I : Set ℤ) (μ : ℤ → ℝ≥0∞) (v : ℤ) : terms L I μ v = ∑' K, I.indicator (termAt L μ v) K := tsum_subtype I (termAt L μ v)
theorem terms_subset {I I' : Set ℤ} (h : I ⊆ I') (μ : ℤ → ℝ≥0∞) (v : ℤ) : terms L I μ v ≤ terms L I' μ v := by
  rw [terms_eq, terms_eq]
  exact ENNReal.tsum_le_tsum fun K => Set.indicator_le_indicator_of_subset h (fun _ => zero_le) K
theorem terms_split (n : ℕ) (μ : ℤ → ℝ≥0∞) (v : ℤ) :
    terms L Set.univ μ v = terms L (Set.Iio 0) μ v + terms L (Set.Ico 0 n) μ v + terms L (Set.Ici n) μ v := by
  simp only [terms_eq, ← ENNReal.tsum_add]
  refine tsum_congr fun K => ?_
  simp only [Set.indicator_apply, Set.mem_univ, Set.mem_Iio, Set.mem_Ico, Set.mem_Ici, if_true]
  split_ifs <;> first | omega | simp
/-- Off its last case the coin has the terms `0 ≤ K < n`. -/
theorem coin_terms (μ : ℤ → ℝ≥0∞) (v : ℤ) : ∑' e, L.coin (e, true) * μ (v - e) = terms L (Set.Ico 0 L.chain) μ v := by
  rw [← mean_ind_snd L.coin true fun e => μ (v - e), Line.coin]
  simp only [mean_bind', mean_pure']
  rw [mean_leading L.chain fun K => mean L.tooth fun e => ind (decide (K < L.chain) = true) *
    μ (v - ((if K < L.chain then (K : ℤ) * (3 * 2 ^ 37) else L.far) + e))]
  have h0 : ind (decide (L.chain < L.chain) = true) = 0 := ind_neg (by simp)
  simp only [h0, zero_mul, mean_const, mul_zero, add_zero]
  rw [terms, ← coe_Ico]
  refine .trans ?_ (Finset.tsum_subtype' (Finset.Ico (0 : ℤ) L.chain) (termAt L μ v)).symm
  refine sum_bij' (fun K _ => (K : ℤ)) (fun K _ => K.toNat) (fun K hK => ?_) (fun K hK => ?_) (fun K _ => ?_) (fun K hK => ?_)
    fun K hK => ?_
  · rw [mem_range] at hK; rw [mem_Ico]; omega
  · rw [mem_Ico] at hK; rw [mem_range]; omega
  · exact Int.toNat_natCast K
  · exact Int.toNat_of_nonneg (mem_Ico.1 hK).1
  · rw [mem_range] at hK
    have e : (2 : ℝ≥0∞) ^ (-((K : ℤ) + 1)) = 2⁻¹ ^ (K + 1) := by
      rw [ENNReal.zpow_neg, ← ENNReal.inv_pow, ← zpow_natCast, Nat.cast_succ]
    rw [termAt, e, if_pos hK, ind_pos (decide_eq_true hK)]
    simp only [one_mul, sub_add_eq_sub_sub]
theorem measurable_free (n : ℤ) : Measurable fun p : ℝ × Vec 257 => dithered (L.Ct - p.1 * L.B * p.2 0 - L.t * p.1 ^ 2 / 2) n :=
  (measurable_dither n).comp (by fun_prop)
theorem freeScore_apply (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℤ) (b : Bool) :
    freeScore L ν (n, b) = freeMass L (ν.restrict (radii b)) n := by
  have := sphereLaw_prob (n := 257) (by norm_num)
  have hS (b : Bool) : MeasurableSet (radii b ×ˢ (Set.univ : Set (Vec 257))) := by
    refine .prod ?_ .univ
    cases b
    · exact radii_false ▸ measurableSet_Ico
    · exact radii_true ▸ measurableSet_Ico.compl
  have e (x : ℤ × Bool) : (fun p : ℝ × Vec 257 => ((·, decide (p.1 ∉ Set.Ico (endAt 0) (endAt 63))) <$>
      dithered (L.Ct - p.1 * L.B * p.2 0 - L.t * p.1 ^ 2 / 2)) x) = (radii x.2 ×ˢ Set.univ).indicator
        fun p : ℝ × Vec 257 => dithered (L.Ct - p.1 * L.B * p.2 0 - L.t * p.1 ^ 2 / 2) x.1 := funext fun p => by
    rw [map_pair_apply, Set.indicator_apply, mul_comm, mul_ind]
    simp only [radii, Set.mem_prod, Set.mem_setOf_eq, Set.mem_univ, and_true]
  rw [freeScore, mix_apply _ fun x => e x ▸ (measurable_free L x.1).indicator (hS _), e,
    lintegral_indicator (hS _), freeMass, Measure.restrict_prod_eq_prod_univ]
theorem freeMass_add (ν ν' : Measure ℝ) [SFinite ν] [SFinite ν'] (n : ℤ) : freeMass L (ν + ν') n = freeMass L ν n + freeMass L ν' n := by
  have := sphereLaw_prob (n := 257) (by norm_num)
  rw [freeMass, Measure.add_prod, lintegral_add_measure]; rfl
theorem freeScore_fst (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℤ) : (freeScore L ν).map (·.1) n = freeMass L ν n := by
  rw [map_fst_bool, freeScore_apply, freeScore_apply, ← freeMass_add, radii_false, radii_true,
    Measure.restrict_add_restrict_compl measurableSet_Ico]
theorem freeScore_false (n : ℤ) : freeScore L (chiLaw 257) (n, false) = freeMass L Prem.inner n := by
  have := chiLaw_prob (n := 257) (by norm_num)
  rw [freeScore_apply, radii_false, Prem.inner]
theorem freeSum_fst (ν : Measure ℝ) [IsProbabilityMeasure ν] (v : ℤ) : (freeSum L ν (Fintype.card ι)).map (·.1) v = sumMass (fun _ : ι => freeMass L ν) v := by
  rw [← sumMass_equiv (Fintype.equivFin ι).symm, ← mean_ind_eq, mean_map, freeSum, mean_map, mean, tsum_pi_prod, sumMass]
  refine tsum_congr fun n => ?_
  simp only [each_apply, ← freeScore_fst, map_fst_bool, ENNReal.tsum_mul_right]
  rw [Subgaussian.tsum_pi (B := fun _ => Bool) fun i b => freeScore L ν (n i, b), mul_ind]
  simp only [tsum_bool]
theorem uncut_eq : uncut L (Fintype.card ι) = sumMass fun _ : ι => freeMass L (chiLaw 257) :=
  have := chiLaw_prob (n := 257) (by norm_num)
  funext (freeSum_fst L _)
theorem uncut_split (v : ℤ) : uncut L (Fintype.card ι) v = sumMass (fun _ : ι => freeMass L Prem.inner) v + beyond L (Fintype.card ι) v := by
  rw [uncut, map_fst_bool, beyond]
  congr 1
  rw [← sumMass_equiv (Fintype.equivFin ι).symm, ← mean_ind_eq, freeSum, mean_map, mean, tsum_pi_prod, sumMass]
  refine tsum_congr fun n => ?_
  rw [tsum_eq_single (fun _ => false) fun t ht => by
    rw [ind_neg fun h => ht (funext (by simpa using congrArg Prod.snd h)), mul_zero]]
  simp only [each_apply, freeScore_false]
  simp [ind]
theorem total_apply (v : ℤ) (b : Bool) : total L (Fintype.card ι) (v, b) = ∑' e, L.coin (e, b) * sumMass (fun _ : ι => freeMass L shells) (v - e) := by
  have := shells_prob
  rw [← mean_ind_eq, ← mean_ind_snd L.coin b fun e => sumMass (fun _ : ι => freeMass L shells) (v - e), total]
  simp only [mean_bind', mean_pure']
  rw [mean_comm]
  refine congrArg _ (funext fun E => ?_)
  rw [← freeSum_fst, ← mean_ind_eq, mean_map, ← mean_mul]
  refine congrArg _ (funext fun n => ?_)
  rw [← ind_and]
  exact ind_congr (by simp only [Prod.mk.injEq, and_comm, eq_sub_iff_add_eq'])
theorem freeMass_inner_le (n : ℤ) : freeMass L Prem.inner n ≤ freeMass L shells n := by
  rw [shells_eq, freeMass_add]
  exact le_self_add
variable {L} in
/-- **Lemma 5 (a).** -/
theorem top_le (h : ℕ) {hi lo v : ℤ} (h1 : L.start - hi ≤ v) (h2 : v < L.start + Row.window - lo) : top L h v ≤ (total L h).map (·.1) v + lack L h hi lo v := by
  have e1 := funext (uncut_split (ι := Fin h) L)
  have e2 := total_apply (ι := Fin h) L v true
  rw [Fintype.card_fin] at e1 e2
  have e3 : terms L (Set.Ico 0 L.chain) (sumMass fun _ : Fin h => freeMass L Prem.inner) v ≤ (total L h).map (·.1) v := by
    rw [map_fst_bool, e2, coin_terms]
    refine le_add_left ((terms_le (k := 1) (fun n => ?_) v).trans_eq (one_mul _))
    simpa using sumMass_le (c := fun _ : Fin h => 1) (fun _ n => (freeMass_inner_le L n).trans_eq (one_mul _).symm) n
  have e4 := congrArg (terms L (Set.Ico 0 L.chain) · v) e1
  rw [top, terms_split L L.chain, lack, if_pos h1, if_pos h2]
  simp only [terms_add] at e4
  rw [show terms L (Set.Ico 0 L.chain) (uncut L h) v = _ from e4]
  refine (add_le_add (add_le_add le_rfl (add_le_add e3 le_rfl)) le_rfl).trans_eq ?_
  ring
theorem terms_zero {f : ι → ℤ → ℝ≥0∞} {i : ι} (h : ∀ n, f i n = 0) (I : Set ℤ) (v : ℤ) : terms L I (sumMass f) v = 0 := by
  have : sumMass f = fun n => 0 * 0 := by
    funext v; simp only [sumMass, mul_zero, ENNReal.tsum_eq_zero, ite_eq_right_iff]
    exact fun n _ => prod_eq_zero (mem_univ i) (h _)
  rw [this, terms_mul, zero_mul]
theorem tsum_onImages {A : Mat} (w : ι → Common.Vec 8 Fq) (f : ι → Coef → ℤ → ℝ≥0∞) {g : ι → ℤ → ℝ≥0∞} {c : ι → ℝ≥0∞}
    (h : ∀ i n, (∑' y, if image A (parts y) = w i then f i y n else 0) ≤ c i * g i n) (I : Set ℤ) (v : ℤ) :
    ∑' y, onImages A w (fun y => terms L I (sumMass fun i => f i (y i)) v) y ≤ (∏ i, c i) * terms L I (sumMass g) v := by
  have e (y : ι → Coef) : onImages A w (fun y => terms L I (sumMass fun i => f i (y i)) v) y =
      terms L I (sumMass fun i n => if image A (parts (y i)) = w i then f i (y i) n else 0) v := by
    unfold onImages; split_ifs with a
    · simp only [a, if_true]
    · obtain ⟨i, hi⟩ := not_forall.1 a
      exact (terms_zero L (i := i) (fun _ => if_neg hi) I v).symm
  simp only [e]
  rw [← terms_tsum]
  refine terms_le (fun n => ?_) v
  rw [tsum_sumMass (fun i y n => if image A (parts y) = w i then f i y n else 0)]
  exact sumMass_le h n

end Glaze.Game.Joined.Rip
