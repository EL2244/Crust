import Pingo.Scores.Proof.Twist.Laws
import Glaze.Proof.Tilt

/-! # The gaps between sorted uniform reals, against independent exponential values divided by their sum -/
noncomputable section
namespace Pingo.Scores.Fixed
open MeasureTheory Real Finset Classical
open scoped ENNReal Matrix
variable {n : ℕ}

def sorted {α : Type} [LinearOrder α] (u : Fin n → α) : Fin n → α := u ∘ Tuple.sort u
def diff (T : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ := T j - (Fin.cons 0 T : Fin (n + 2) → ℝ) j.castSucc
def gaps (t : Fin n → ℝ) : Fin (n + 1) → ℝ := diff (Fin.snoc (α := fun _ => ℝ) t 1)
def cube (n : ℕ) : Set (Fin n → ℝ) := Set.univ.pi fun _ => Set.Ico 0 1

theorem sorted_eq {α : Type} [LinearOrder α] {u : Fin n → α} {σ : Equiv.Perm (Fin n)} (h : Monotone (u ∘ σ)) : u ∘ σ = sorted u :=
  Tuple.comp_sort_eq_comp_iff_monotone.2 h

theorem measurable_sorted : Measurable (sorted : (Fin n → ℝ) → _) := fun B hB => by
  have e : sorted ⁻¹' B = ⋃ σ : Equiv.Perm (Fin n), (⋂ i, ⋂ j, {u : Fin n → ℝ | i ≤ j → u (σ i) ≤ u (σ j)}) ∩ (· ∘ σ) ⁻¹' B := by
    ext u
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    exact ⟨fun h => ⟨_, fun i j l => Tuple.monotone_sort u l, h⟩, fun ⟨σ, m, h⟩ => sorted_eq (fun i j l => m i j l) ▸ h⟩
  rw [e]
  refine .iUnion fun σ => (MeasurableSet.iInter fun i => .iInter fun j => ?_).inter
    (Measurable.of_eval (fun i => measurable_pi_apply (σ i)) hB)
  by_cases l : i ≤ j
  · simpa only [l, forall_true_left] using measurableSet_le (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))
  · simp only [l, IsEmpty.forall_iff, Set.setOf_true, MeasurableSet.univ]

theorem measurable_diff : Measurable (diff : (Fin (n + 1) → ℝ) → _) := Measurable.of_eval fun j => by
  refine (measurable_pi_apply j).sub ?_
  cases j using Fin.cases with
  | zero => exact measurable_const
  | succ i => simpa only [← Fin.succ_castSucc, Fin.cons_succ] using measurable_pi_apply i.castSucc

theorem measurable_snoc : Measurable fun p : ℝ × (Fin n → ℝ) => (Fin.snoc (α := fun _ => ℝ) p.2 p.1 : Fin (n + 1) → ℝ) :=
  Measurable.of_eval fun j => by
    cases j using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using measurable_fst
    | cast i => simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply i).comp measurable_snd

theorem measurable_gaps : Measurable (gaps : (Fin n → ℝ) → _) :=
  measurable_diff.comp (measurable_snoc.comp (measurable_const.prodMk measurable_id))

theorem diff_smul (s : ℝ) (T : Fin (n + 1) → ℝ) : diff (s • T) = s • diff T := funext fun j => by
  cases j using Fin.cases with
  | zero => simp [diff]
  | succ i => simp only [diff, ← Fin.succ_castSucc, Fin.cons_succ, Pi.smul_apply, smul_eq_mul, mul_sub]

theorem snoc_smul (s : ℝ) (t : Fin n → ℝ) :
    (Fin.snoc (α := fun _ => ℝ) (s • t) s : Fin (n + 1) → ℝ) = s • (Fin.snoc (α := fun _ => ℝ) t 1 : Fin (n + 1) → ℝ) := funext fun j => by
  cases j using Fin.lastCases <;> simp

theorem gaps_nonneg {t : Fin n → ℝ} (m : Monotone t) (h : ∀ i, t i ∈ Set.Ico (0 : ℝ) 1) (j : Fin (n + 1)) : 0 ≤ gaps t j := by
  refine sub_nonneg.2 ?_
  cases j using Fin.cases with
  | zero =>
    rw [Fin.castSucc_zero, Fin.cons_zero]
    cases (0 : Fin (n + 1)) using Fin.lastCases with
    | last => simp
    | cast i => simpa using (h i).1
  | succ i =>
    rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.snoc_castSucc]
    cases e : i.succ using Fin.lastCases with
    | last => simpa using (h i).2.le
    | cast k => rw [Fin.snoc_castSucc]; exact m (by have := congrArg Fin.val e; simp at this; exact Fin.le_def.2 (by omega))

/-- Partial sums. -/
def sums (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i j => if j ≤ i then 1 else 0

theorem diff_sums (E : Fin (n + 1) → ℝ) : diff (sums n *ᵥ E) = E := funext fun j => by
  cases j using Fin.cases with
  | zero => simp [diff, sums, Matrix.mulVec, dotProduct]
  | succ i =>
    simp only [diff, ← Fin.succ_castSucc, Fin.cons_succ, sums, Matrix.mulVec, dotProduct, ← sum_sub_distrib]
    rw [sum_eq_single i.succ (fun k _ hk => by
      have : k ≤ i.succ ↔ k ≤ i.castSucc := by
        have := Fin.val_ne_of_ne hk
        simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc] at *; omega
      simp only [this, sub_self]) (by simp), if_pos le_rfl, if_neg i.castSucc_lt_succ.not_ge]
    ring

theorem preserving_sums : MeasurePreserving (fun E => sums n *ᵥ E) volume volume := by
  have d : (sums n).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular (sums n) fun i j h => if_neg (not_le.2 h)]; simp [sums]
  have := Real.map_matrix_volume_pi_eq_smul_volume_pi (M := sums n) (d ▸ one_ne_zero)
  rw [d] at this
  exact ⟨(Matrix.toLin' (sums n)).continuous_of_finiteDimensional.measurable, this.trans (by simp)⟩

/-- The density of an exponential value. -/
def expo (x : ℝ) : ℝ := if 0 ≤ x then exp (-x) else 0

theorem measurable_expo : Measurable expo := Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

theorem map_neg_log : (volume.restrict (Set.Ico (0 : ℝ) 1)).map (fun u => -log u) = volume.withDensity fun x => .ofReal (expo x) := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have e : Set.Ioo (0 : ℝ) 1 = (fun x => exp (-x)) '' Set.Ioi 0 := by
    ext x
    exact ⟨fun ⟨a, b⟩ => ⟨-log x, neg_pos.2 (log_neg a b), by simp [exp_log a]⟩,
      by rintro ⟨r, a, rfl⟩; exact ⟨exp_pos _, exp_lt_one_iff.2 (neg_neg_of_pos a)⟩⟩
  rw [lintegral_map hg (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ measurable_expo.ennreal_ofReal hg,
    ← setLIntegral_congr Ioo_ae_eq_Ico, e, lintegral_image_eq_lintegral_abs_deriv_mul (f := fun x => exp (-x)) (f' := fun x => -exp (-x))
      measurableSet_Ioi
      (fun x _ => (((hasDerivAt_id x).fun_neg.exp).congr_deriv (by simp)).hasDerivWithinAt)
      (fun a _ b _ h => neg_injective (exp_injective h)), setLIntegral_congr Ioi_ae_eq_Ici, ← lintegral_indicator measurableSet_Ici]
  refine lintegral_congr fun x => ?_
  by_cases h : 0 ≤ x
  · rw [Set.indicator_of_mem (show x ∈ Set.Ici 0 from h), Pi.mul_apply, expo, if_pos h, abs_neg, abs_of_pos (exp_pos _), log_exp, neg_neg]
  · rw [Set.indicator_of_notMem (show x ∉ Set.Ici 0 from h), Pi.mul_apply, expo, if_neg h]; simp

theorem integrable_expo : Integrable expo := by
  have : expo = (Set.Ici 0).indicator fun x => exp (-x) := funext fun x => by rw [Set.indicator_apply]; rfl
  rw [this, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  simpa using exp_neg_integrableOn_Ioi 0 one_pos

theorem prod_expo (E : Fin (n + 1) → ℝ) : ∏ j, expo (E j) = if ∀ j, 0 ≤ E j then exp (-∑ j, E j) else 0 := by
  split_ifs with h
  · rw [← sum_neg_distrib, exp_sum]; exact prod_congr rfl fun j _ => if_pos (h j)
  · obtain ⟨j, hj⟩ := not_forall.1 h; exact prod_eq_zero (mem_univ j) (if_neg hj)

theorem lintegral_factorial : ∫⁻ s in Set.Ioi (0 : ℝ), .ofReal (exp (-s) * s ^ n) = n.factorial := by
  have i := Real.GammaIntegral_convergent (s := n + 1) (by positivity)
  have g := Real.Gamma_eq_integral (s := n + 1) (by positivity)
  simp only [add_sub_cancel_right, rpow_natCast] at i g
  rw [← ofReal_integral_eq_lintegral_ofReal i (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
    mul_nonneg (exp_pos _).le (pow_nonneg (le_of_lt hx) _)), ← g, Real.Gamma_nat_eq_factorial, ENNReal.ofReal_natCast]

theorem gaps_le {F : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) (h : ∀ s : ℝ, 0 < s → ∀ x, F (s • x) = F x) :
    ∫⁻ u in cube n, F (gaps (sorted u)) ≤ ∫⁻ w, F (fun j => -log (w j)) ∂Measure.pi fun _ => volume.restrict (Set.Ico (0 : ℝ) 1) := by
  let G (T : Fin (n + 1) → ℝ) : ℝ≥0∞ := if ∀ j, 0 ≤ diff T j then F (diff T) else 0
  have mP : MeasurableSet {E : Fin (n + 1) → ℝ | ∀ j, 0 ≤ E j} := by
    rw [Set.setOf_forall]; exact .iInter fun j => measurableSet_le measurable_const (measurable_pi_apply j)
  have mG : Measurable G := (Measurable.ite mP hF measurable_const).comp measurable_diff
  have mS : Measurable fun t : Fin n → ℝ => G (Fin.snoc (α := fun _ => ℝ) t 1) :=
    mG.comp (measurable_snoc.comp (measurable_const.prodMk measurable_id))
  have hG : ∀ s : ℝ, 0 < s → ∀ T, G (s • T) = G T := fun s hs T => by
    simp only [G, diff_smul, h s hs, Pi.smul_apply, smul_eq_mul, mul_nonneg_iff_of_pos_left hs]
  have left : ∫⁻ u in cube n, F (gaps (sorted u)) ≤ n.factorial * ∫⁻ t : Fin n → ℝ, G (Fin.snoc (α := fun _ => ℝ) t 1) := by
    have perm : ∀ σ : Equiv.Perm (Fin n), MeasurePreserving (fun u : Fin n → ℝ => u ∘ σ) volume volume := fun σ =>
      (volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ).symm _
    calc _ ≤ ∫⁻ u, ∑ σ : Equiv.Perm (Fin n), G (Fin.snoc (α := fun _ => ℝ) (u ∘ σ) 1) := by
          refine (setLIntegral_mono' (MeasurableSet.univ_pi fun _ => measurableSet_Ico) fun u hu => ?_).trans
            (setLIntegral_le_lintegral _ _)
          refine le_trans (le_of_eq ?_) (single_le_sum (f := fun σ : Equiv.Perm (Fin n) => G (Fin.snoc (α := fun _ => ℝ) (u ∘ σ) 1))
            (fun _ _ => zero_le) (mem_univ (Tuple.sort u)))
          exact (if_pos (gaps_nonneg (Tuple.monotone_sort u) fun i => hu _ trivial)).symm
      _ = _ := by
          rw [lintegral_finset_sum _ (f := fun (σ : Equiv.Perm (Fin n)) (u : Fin n → ℝ) => G (Fin.snoc (α := fun _ => ℝ) (u ∘ σ) 1))
            fun σ _ => mS.comp (perm σ).measurable,
            sum_congr rfl fun σ _ => (perm σ).lintegral_comp mS, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
  refine left.trans ?_
  have ml : Measurable fun u : ℝ => -log u := by fun_prop
  haveI : ∀ _ : Fin (n + 1), IsProbabilityMeasure ((volume.restrict (Set.Ico (0 : ℝ) 1)).map fun u => -log u) := fun _ =>
    (Measure.isProbabilityMeasure_map_iff ml.aemeasurable).2 inferInstance
  have mH : Measurable fun T : Fin (n + 1) → ℝ => ENNReal.ofReal (exp (-T (Fin.last n))) * G T := (by fun_prop : Measurable
    fun T : Fin (n + 1) → ℝ => ENNReal.ofReal (exp (-T (Fin.last n)))).mul mG
  rw [← lintegral_map (g := fun (w : Fin (n + 1) → ℝ) j => -log (w j)) hF
    (Measurable.of_eval fun j => ml.comp (measurable_pi_apply j)),
    Measure.pi_map_pi fun _ => ml.aemeasurable]
  simp only [map_neg_log]
  rw [Glaze.Proof.pi_withDensity _ _ (fun _ => measurable_expo) (fun _ x => by unfold expo; split_ifs; exacts [(exp_pos _).le, le_rfl])
    fun _ => integrable_expo, lintegral_withDensity_eq_lintegral_mul _
      (f := fun y : Fin (n + 1) → ℝ => ENNReal.ofReal (∏ i, expo (y i))) (Finset.measurable_prod _ fun j _ =>
      measurable_expo.comp (measurable_pi_apply j)).ennreal_ofReal hF]
  calc _ = ∫⁻ s in Set.Ioi (0 : ℝ), .ofReal (exp (-s)) * ∫⁻ t : Fin n → ℝ, G (Fin.snoc (α := fun _ => ℝ) t s) := by
        rw [← lintegral_factorial, ← lintegral_mul_const _ (by fun_prop)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        have s0 : 0 < s := hs
        have m : Measurable fun t : Fin n → ℝ => G (Fin.snoc (α := fun _ => ℝ) t s) :=
          mG.comp (measurable_snoc.comp (measurable_const.prodMk measurable_id))
        have e := lintegral_map (μ := (volume : Measure (Fin n → ℝ))) m (measurable_const_smul s)
        rw [Measure.map_addHaar_smul _ s0.ne', lintegral_smul_measure, Module.finrank_fin_fun, smul_eq_mul,
          abs_of_pos (by positivity)] at e
        simp only [snoc_smul, hG s s0] at e
        rw [← e, ENNReal.ofReal_mul (exp_pos _).le, mul_assoc, ← mul_assoc (ENNReal.ofReal (s ^ n)),
          ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
    _ ≤ ∫⁻ s : ℝ, ∫⁻ t : Fin n → ℝ, .ofReal (exp (-s)) * G (Fin.snoc (α := fun _ => ℝ) t s) := by
        simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact setLIntegral_le_lintegral _ _
    _ = ∫⁻ T : Fin (n + 1) → ℝ, .ofReal (exp (-T (Fin.last n))) * G T := by
        rw [← ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm _).lintegral_comp mH,
          Measure.volume_eq_prod]
        refine Eq.trans (lintegral_congr fun s => lintegral_congr fun t => ?_)
          (lintegral_prod _ (mH.comp (MeasurableEquiv.measurable _)).aemeasurable).symm
        have : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm (s, t) =
          Fin.snoc (α := fun _ => ℝ) t s := Fin.insertNth_last' s t
        rw [Function.comp_apply, this, Fin.snoc_last]
    _ = _ := by
        rw [← preserving_sums.lintegral_comp mH]
        refine lintegral_congr fun E => ?_
        have : (sums n *ᵥ E) (Fin.last n) = ∑ j, E j := by simp [sums, Matrix.mulVec, dotProduct, Fin.le_last]
        simp only [G, diff_sums, this, Pi.mul_apply, prod_expo]
        split_ifs <;> simp

end Pingo.Scores.Fixed
