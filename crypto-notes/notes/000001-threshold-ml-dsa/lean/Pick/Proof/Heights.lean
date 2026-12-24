import Pick.Proof.Order

/-! # The ranked pick: the identity, the full height and the lost heights -/
noncomputable section
namespace Pick
open Classical MeasureTheory Finset Real
open Set (Ici Ioc)
open scoped ENNReal

namespace Attempt
variable {J : ℕ} (a : Attempt J)

lemma total_pos (hJ : 0 < J) : 0 < a.total :=
  Finset.sum_pos (fun _ _ => exp_pos _) ⟨⟨0, hJ⟩, mem_univ _⟩

lemma measurableSet_mem_passes (hA : a.Ok) (j : Fin J) : MeasurableSet {V : ℝ | j ∈ a.passes V} := by
  have : {V : ℝ | j ∈ a.passes V} = (fun V => a.score j - log V) ⁻¹' a.accept j := by
    ext V; simp [passes]
  rw [this]
  exact (measurable_const.sub measurable_log) (hA j).1

lemma measurableSet_passes_eq (hA : a.Ok) (S : Finset (Fin J)) : MeasurableSet {V : ℝ | a.passes V = S} := by
  have : {V : ℝ | a.passes V = S} = ⋂ j, {V | j ∈ a.passes V ↔ j ∈ S} := by
    ext V; simp [Finset.ext_iff]
  rw [this]
  refine MeasurableSet.iInter fun j => ?_
  by_cases hj : j ∈ S
  · have e : {V : ℝ | j ∈ a.passes V ↔ j ∈ S} = {V | j ∈ a.passes V} := by ext; simp [hj]
    rw [e]; exact a.measurableSet_mem_passes hA j
  · have e : {V : ℝ | j ∈ a.passes V ↔ j ∈ S} = {V | j ∈ a.passes V}ᶜ := by ext; simp [hj]
    rw [e]; exact (a.measurableSet_mem_passes hA j).compl

/-- Any property of the passing set is measurable in the height. -/
lemma measurableSet_of_passes (hA : a.Ok) (p : Finset (Fin J) → Prop) :
    MeasurableSet {V : ℝ | p (a.passes V)} := by
  have : {V : ℝ | p (a.passes V)} = ⋃ S ∈ (univ.filter p : Finset (Finset (Fin J))), {V | a.passes V = S} := by
    ext V; simp
  rw [this]
  exact Finset.measurableSet_biUnion _ fun S _ => a.measurableSet_passes_eq hA S

lemma measurableSet_picks (hA : a.Ok) (i k : Fin J) : MeasurableSet {V : ℝ | a.Picks i V k} :=
  a.measurableSet_of_passes hA fun S => k ∈ S ∧ (S.filter (· ≤ k)).card = i.val + 1

lemma picks_unique_rank {i i' : Fin J} {V : ℝ} {k : Fin J} (h : a.Picks i V k) (h' : a.Picks i' V k) : i = i' :=
  Fin.ext (by have := h.2.symm.trans h'.2; omega)

lemma place_lt {V : ℝ} {k k' : Fin J} (hkk : k < k') (hk' : k' ∈ a.passes V) : a.place V k < a.place V k' := by
  unfold place
  apply card_lt_card
  refine ⟨fun j hj => ?_, fun hsub => ?_⟩
  · simp only [mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.trans hkk.le⟩
  · have := hsub (mem_filter.mpr ⟨hk', le_rfl⟩)
    simp only [mem_filter] at this
    exact absurd this.2 (not_le.mpr hkk)

lemma picks_unique {i : Fin J} {V : ℝ} {k k' : Fin J} (h : a.Picks i V k) (h' : a.Picks i V k') : k = k' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := a.place_lt hlt h'.1; rw [h.2, h'.2] at this; omega
  · have := a.place_lt hlt h.1; rw [h.2, h'.2] at this; omega

lemma place_pos {V : ℝ} {k : Fin J} (hk : k ∈ a.passes V) : 0 < a.place V k :=
  card_pos.mpr ⟨k, mem_filter.mpr ⟨hk, le_rfl⟩⟩

lemma place_le {V : ℝ} (k : Fin J) : a.place V k ≤ J :=
  (card_le_card (filter_subset _ _)).trans ((card_le_univ _).trans (by simp))

/-- A passing challenge is picked by the rank one below its place. -/
lemma exists_picks {V : ℝ} {k : Fin J} (hk : k ∈ a.passes V) : ∃ i : Fin J, a.Picks i V k := by
  have h1 := a.place_pos hk
  have h2 := a.place_le (V := V) k
  exact ⟨⟨a.place V k - 1, by omega⟩, hk, by simp; omega⟩

lemma kept_eq : a.kept = fun k => ⋃ i, Ioc 0 (exp (a.cap i)) ∩ {V | a.Picks i V k} := by
  funext k; ext V
  simp only [kept, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ioc]
  constructor
  · rintro ⟨hV, i, hp, hle⟩; exact ⟨i, ⟨hV, hle⟩, hp⟩
  · rintro ⟨i, ⟨hV, hle⟩, hp⟩; exact ⟨hV, i, hp, hle⟩

lemma measurableSet_kept (hA : a.Ok) (k : Fin J) : MeasurableSet (a.kept k) := by
  rw [kept_eq]
  exact MeasurableSet.iUnion fun i => measurableSet_Ioc.inter (a.measurableSet_picks hA i k)

lemma measurableSet_passing (hA : a.Ok) (k : Fin J) : MeasurableSet (a.passing k) :=
  measurableSet_Ioi.inter (a.measurableSet_mem_passes hA k)

lemma kept_subset (k : Fin J) : a.kept k ⊆ a.passing k := fun _ ⟨hV, _, hp, _⟩ => ⟨hV, hp.1⟩

/-- Where challenge `k` passes, `V ≤ e^{θ_k}`. -/
lemma passing_subset (hA : a.Ok) (k : Fin J) : a.passing k ⊆ Ioc 0 (exp (a.score k)) := by
  rintro V ⟨hV, hk⟩
  refine ⟨hV, ?_⟩
  have h0 : 0 ≤ a.score k - log V := (hA k).2 (by simpa [passes] using hk)
  calc V = exp (log V) := (exp_log hV).symm
    _ ≤ exp (a.score k) := exp_le_exp.mpr (by linarith)

lemma volume_passing_lt_top (hA : a.Ok) (k : Fin J) : volume (a.passing k) < ⊤ :=
  (measure_mono (a.passing_subset hA k)).trans_lt (by simp)

end Attempt

theorem isLaw : IsLaw := by
  intro J a hJ
  constructor
  have hZ := a.total_pos hJ
  simp only [Attempt.rankLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_prod, Measure.map_apply measurable_prodMk_left MeasurableSet.univ, Set.preimage_univ,
    Attempt.uniformIoc, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc, sub_zero]
  have h1 : ∀ i, (ENNReal.ofReal (exp (a.cap i)))⁻¹ * ENNReal.ofReal (exp (a.cap i)) = 1 := fun i =>
    ENNReal.inv_mul_cancel (by simp [exp_pos]) ENNReal.ofReal_ne_top
  simp only [h1, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity), ← Finset.sum_div]
  have e : (∑ i, exp (a.cap i)) / a.total = 1 := div_self hZ.ne'
  rw [e, ENNReal.ofReal_one]

theorem identity : Identity := by
  intro J a hA k
  have hJ : 0 < J := k.pos
  have hZ := a.total_pos hJ
  have hS : MeasurableSet {p : Fin J × ℝ | a.Picks p.1 p.2 k} := by
    have : {p : Fin J × ℝ | a.Picks p.1 p.2 k} = ⋃ i, Prod.fst ⁻¹' {i} ∩ Prod.snd ⁻¹' {V | a.Picks i V k} := by
      ext ⟨i, V⟩; simp
    rw [this]
    exact MeasurableSet.iUnion fun i =>
      (measurable_fst (measurableSet_singleton i)).inter (measurable_snd (a.measurableSet_picks hA i k))
  have hmass : a.rankLaw {p | a.Picks p.1 p.2 k} =
      ∑ i, ENNReal.ofReal (a.total⁻¹) * volume (Ioc 0 (exp (a.cap i)) ∩ {V | a.Picks i V k}) := by
    simp only [Attempt.rankLaw, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hS, Attempt.uniformIoc]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpre : Prod.mk i ⁻¹' {p : Fin J × ℝ | a.Picks p.1 p.2 k} = {V | a.Picks i V k} := rfl
    rw [hpre, Measure.restrict_apply (a.measurableSet_picks hA i k), Set.inter_comm, ← mul_assoc]
    congr 1
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (exp_pos _).le, mul_comm (ENNReal.ofReal (exp _)), mul_assoc,
      ENNReal.mul_inv_cancel (by simp [exp_pos]) ENNReal.ofReal_ne_top, mul_one]
  have hunion : volume (a.kept k) = ∑ i, volume (Ioc 0 (exp (a.cap i)) ∩ {V | a.Picks i V k}) := by
    rw [a.kept_eq, measure_iUnion _ fun i => measurableSet_Ioc.inter (a.measurableSet_picks hA i k), tsum_fintype]
    intro i i' hii
    rw [Function.onFun, Set.disjoint_left]
    rintro V ⟨_, h⟩ ⟨_, h'⟩
    exact hii (a.picks_unique_rank h h')
  rw [Attempt.mass, measureReal_def, hmass, ← Finset.mul_sum, ← hunion, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hZ.le), measureReal_def, div_eq_inv_mul]

theorem fullHeight : FullHeight := by
  intro J a hA k
  set θ := a.score k
  set A := a.accept k
  have himage : a.passing k = (fun t => exp (θ - t)) '' A := by
    ext V
    simp only [Attempt.passing, Attempt.passes, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Set.mem_image]
    constructor
    · rintro ⟨hV, h⟩
      exact ⟨θ - log V, h, by rw [sub_sub_cancel, exp_log hV]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨exp_pos _, by rw [log_exp, sub_sub_cancel]; exact ht⟩
  have hderiv : ∀ t ∈ A, HasDerivWithinAt (fun t => exp (θ - t)) (-exp (θ - t)) A t := by
    intro t _
    have := ((hasDerivAt_id t).const_sub θ).exp
    simpa using this.hasDerivWithinAt
  have hinj : Set.InjOn (fun t => exp (θ - t)) A := by
    intro t _ t' _ h
    have := exp_injective h
    linarith
  have hint : MeasureTheory.IntegrableOn (fun t => exp (θ - t)) A := by
    have : MeasureTheory.IntegrableOn (fun t => exp θ * exp (-t)) (Set.Ioi (-1)) :=
      (integrableOn_exp_neg_Ioi (-1)).const_mul _
    refine (this.mono_set fun t ht => ?_).congr_fun (fun t _ => by show exp θ * exp (-t) = exp (θ - t); rw [← exp_add]; ring_nf) (hA k).1
    have := (hA k).2 ht; simp only [Set.mem_Ici] at this; simp only [Set.mem_Ioi]; linarith
  rw [himage, ← MeasureTheory.setLIntegral_one,
    MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul (hA k).1 hderiv hinj]
  simp only [abs_neg, abs_of_pos (exp_pos _), mul_one]
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun t => (exp_pos _).le)]
  congr 1
  rw [Attempt.weight, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun (hA k).1 fun t _ => ?_
  rw [← exp_add]; ring_nf

theorem lostHeights : LostHeights := by
  intro J a hA
  -- the lost heights of challenge `k` at rank `i`
  let L : Fin J → Fin J → Set ℝ := fun i k => {V | a.Picks i V k ∧ exp (a.cap i) < V}
  have hL : ∀ k, a.passing k \ a.kept k ⊆ ⋃ i, L i k := by
    rintro k V ⟨⟨hV, hk⟩, hnot⟩
    obtain ⟨i, hi⟩ := a.exists_picks hk
    refine Set.mem_iUnion.mpr ⟨i, hi, ?_⟩
    by_contra hle
    exact hnot ⟨hV, i, hi, not_lt.mp hle⟩
  have hLm : ∀ i k, MeasurableSet (L i k) := fun i k =>
    (a.measurableSet_picks hA i k).inter measurableSet_Ioi
  have hLi : ∀ i, ⋃ k, L i k ⊆ Ioc (exp (a.cap i)) (exp (kthLargest a.score i)) := by
    intro i V hV
    obtain ⟨k, hp, hlt⟩ := Set.mem_iUnion.mp hV
    refine ⟨hlt, ?_⟩
    have hVpos : 0 < V := (exp_pos _).trans hlt
    have hreach : i.val + 1 ≤ reach a.score (log V) := by
      rw [← hp.2]
      apply card_le_card
      intro j hj
      simp only [mem_filter, Attempt.passes, mem_univ, true_and] at hj ⊢
      have := (hA j).2 hj.1
      simp only [Set.mem_Ici] at this
      linarith
    have := le_kthLargest a.score i hreach
    calc V = exp (log V) := (exp_log hVpos).symm
      _ ≤ _ := exp_le_exp.mpr this
  have hdisj : ∀ i, Pairwise (Function.onFun Disjoint (L i)) := by
    intro i k k' hkk
    rw [Function.onFun, Set.disjoint_left]
    rintro V ⟨h, _⟩ ⟨h', _⟩
    exact hkk (a.picks_unique h h')
  have hmain : ∑ k, volume (a.passing k \ a.kept k) ≤
      ∑ i, ENNReal.ofReal (exp (kthLargest a.score i) - exp (a.cap i)) := by
    calc ∑ k, volume (a.passing k \ a.kept k) ≤ ∑ k, ∑ i, volume (L i k) :=
          Finset.sum_le_sum fun k _ => (measure_mono (hL k)).trans (measure_iUnion_fintype_le _ _)
      _ = ∑ i, ∑ k, volume (L i k) := Finset.sum_comm
      _ = ∑ i, volume (⋃ k, L i k) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [measure_iUnion (hdisj i) (hLm i), tsum_fintype]
      _ ≤ ∑ i, ENNReal.ofReal (exp (kthLargest a.score i) - exp (a.cap i)) :=
          Finset.sum_le_sum fun i _ => (measure_mono (hLi i)).trans (by rw [Real.volume_Ioc])
  have hfin : ∀ k, volume (a.passing k \ a.kept k) ≠ ⊤ := fun k =>
    ((measure_mono Set.sdiff_subset).trans_lt (a.volume_passing_lt_top hA k)).ne
  calc ∑ k, volume.real (a.passing k \ a.kept k) = (∑ k, volume (a.passing k \ a.kept k)).toReal := by
        rw [ENNReal.toReal_sum fun k _ => hfin k]; rfl
    _ ≤ (∑ i, ENNReal.ofReal (exp (kthLargest a.score i) - exp (a.cap i))).toReal :=
        ENNReal.toReal_mono (by simp) hmain
    _ = ∑ i, max 0 (exp (kthLargest a.score i) - exp (a.cap i)) := by
        rw [ENNReal.toReal_sum fun i _ => ENNReal.ofReal_ne_top]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.toReal_ofReal', max_comm]

theorem massIdentity : MassIdentity := by
  intro J a hA
  have hw : ∀ k, volume.real (a.passing k) = exp (a.score k) * a.weight k := by
    intro k
    rw [measureReal_def, fullHeight J a hA k, ENNReal.toReal_ofReal]
    exact mul_nonneg (exp_pos _).le
      (MeasureTheory.setIntegral_nonneg (hA k).1 fun t _ => (exp_pos _).le)
  have hmass : ∀ k, a.mass k = volume.real (a.kept k) / a.total := identity J a hA
  have hideal : ∀ k, a.ideal k = volume.real (a.passing k) / a.total := fun k => by rw [Attempt.ideal, hw]
  have hdiff : ∀ k, volume.real (a.passing k) - volume.real (a.kept k) = volume.real (a.passing k \ a.kept k) :=
    fun k => (measureReal_sdiff (a.kept_subset k) (a.measurableSet_kept hA k)
      (a.volume_passing_lt_top hA k).ne).symm
  by_cases hJ : J = 0
  · subst hJ
    refine ⟨fun k => k.elim0, ?_⟩
    simp [Attempt.lost, Attempt.total]
  have hZ := a.total_pos (Nat.pos_of_ne_zero hJ)
  refine ⟨fun k => ?_, ?_⟩
  · rw [hmass, hideal]
    exact div_le_div_of_nonneg_right (measureReal_mono (a.kept_subset k)
      (a.volume_passing_lt_top hA k).ne) hZ.le
  · calc ∑ k, (a.ideal k - a.mass k) = (∑ k, volume.real (a.passing k \ a.kept k)) / a.total := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hmass, hideal, ← sub_div, hdiff]
      _ ≤ a.lost := by
          rw [Attempt.lost]
          exact div_le_div_of_nonneg_right (lostHeights J a hA) hZ.le

end Pick
