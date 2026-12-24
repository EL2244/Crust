import LowerBounds.Reject.AnyLaw.Proof.PlainFixed
import LowerBounds.Reject.AnyLaw.Proof.PlainRect
/-! # The bound for plain tests -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw
open MeasureTheory Function Finset Real
open LowerBounds.Reject.Gauss (hell)
open scoped ENNReal NNReal

variable {T : ℕ} {D U G Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace U] [MeasurableSpace G] [AddCommGroup G]
  [MeasurableAdd₂ G] [MeasurableNeg G] [MeasurableSpace Ω] {P : Plain T D U G Ω Msg}

namespace Plain

omit [MeasurableAdd₂ G] [MeasurableNeg G] in
theorem prob_play (h : P.Ok) (d : D) : IsProbabilityMeasure (P.play d) := by
  have := h.1.2.2.1
  have := h.2.1
  have : ∀ i, IsProbabilityMeasure (P.pieceDist i d) := fun i => ⟨by simpa [Parties.pieceDist] using (h.1.2.2.2.1 i).2 d⟩
  unfold play Parties.stateDist
  infer_instance

omit [MeasurableAdd₂ G] [MeasurableNeg G] in
/-- A mean over honest play is measurable in the data. -/
theorem measurable_mean (h : P.Ok) {g : D × (Fin T → (U × G) × Ω) → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun d => ∫⁻ x, g (d, x) ∂P.play d := by
  have := h.1.1.1
  have := h.1.2.2.1
  have := h.2.1
  have hp : ∀ i, Measurable fun p : D × (U × G) × Ω => (P.piece i p.1 p.2.1.2 : ℝ≥0∞) := fun i =>
    ((h.1.2.2.2.1 i).1.comp (measurable_fst.prodMk measurable_snd.fst.snd)).coe_nnreal_ennreal
  have hP : Measurable fun p : D × (Fin T → (U × G) × Ω) => ∏ i, (P.piece i p.1 (p.2 i).1.2 : ℝ≥0∞) :=
    Finset.measurable_prod _ fun i _ => (hp i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have e1 : ∀ d i, (P.stateDist i d).prod (P.coins i) =
      (((P.key i).prod P.vol).prod (P.coins i)).withDensity fun s => P.piece i d s.1.2 := fun d i => by
    have h1 : Measurable fun y => (P.piece i d y : ℝ≥0∞) := ((h.1.2.2.2.1 i).1.comp measurable_prodMk_left).coe_nnreal_ennreal
    rw [Parties.stateDist, Parties.pieceDist, prod_withDensity_right h1,
      prod_withDensity_left (by exact h1.comp measurable_snd)]
  have e : ∀ d, ∫⁻ x, g (d, x) ∂P.play d = ∫⁻ x, (∏ i, (P.piece i d (x i).1.2 : ℝ≥0∞)) * g (d, x)
      ∂Measure.pi fun i => ((P.key i).prod P.vol).prod (P.coins i) := fun d => by
    have : ∀ i, IsProbabilityMeasure (P.pieceDist i d) := fun i => ⟨by simpa [Parties.pieceDist] using (h.1.2.2.2.1 i).2 d⟩
    have fin : ∀ i, ∫⁻ s, (P.piece i d s.1.2 : ℝ≥0∞) ∂((P.key i).prod P.vol).prod (P.coins i) ≠ ∞ := fun i => by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← e1, Parties.stateDist]
      exact measure_ne_top _ _
    rw [play]
    simp_rw [e1]
    rw [Pi.pi_withDensity _ (fun i => by exact (hp i).comp measurable_prodMk_left) fin]
    exact lintegral_withDensity_eq_lintegral_mul _ (hP.comp measurable_prodMk_left) (hg.comp measurable_prodMk_left)
  simp_rw [e]
  exact (hP.mul hg).lintegral_prod_right'

omit [MeasurableNeg G] in
theorem measurable_response (h : P.Ok) : Measurable fun p : D × U × G => P.response p.1 p.2 :=
  measurable_snd.snd.add (h.1.2.2.2.2.1.comp (measurable_fst.prodMk measurable_snd.fst))

/-- The integrand of the error. -/
def term (P : Plain T D U G Ω Msg) (j : Fin T) (S : D × (Fin T → (U × G) × Ω) × G → ℝ≥0) (tr : List Msg)
    (p : ((D × (Fin T → (U × G) × Ω)) × U) × G) : ℝ≥0∞ :=
  ENNReal.ofReal (hell (P.density j p.1.1.1 (P.chance j p.1.1.1 p.1.1.2 tr) p.1.2 p.2) (S (p.1.1.1, p.1.1.2, p.2)))

theorem measurable_term (h : P.Ok) (j : Fin T) {S : D × (Fin T → (U × G) × Ω) × G → ℝ≥0} (hS : Measurable S)
    (tr : List Msg) : Measurable (P.term j S tr) := by
  have := h.2.1 j
  have h1 : Measurable fun q : ((D × (Fin T → (U × G) × Ω)) × U × G) × Ω => update q.1.1.2 j (q.1.2, q.2) :=
    measurable_update'.comp (measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have h2 : Measurable fun q : (D × (Fin T → (U × G) × Ω)) × U × G =>
      P.coins j {ω | P.Passes q.1.1 (update q.1.2 j (q.2, ω)) tr} :=
    measurable_measure_prodMk_left (ν := P.coins j) ((measurable_fst.fst.fst.prodMk h1) (measurableSet_passes h tr))
  have h3 : Measurable fun q : D × (Fin T → (U × G) × Ω) => fun i => P.response q.1 (q.2 i).1 :=
    Measurable.of_eval fun i =>
      (measurable_response h).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd).fst)
  have h4 : Measurable fun q : (D × (Fin T → (U × G) × Ω)) × U × G => P.chance j q.1.1 q.1.2 tr q.2 :=
    h2.ennreal_toReal.mul (h.1.2.2.2.2.2.1.comp (measurable_fst.fst.prodMk (measurable_update'.comp
      ((h3.comp measurable_fst).prodMk ((measurable_response h).comp (measurable_fst.fst.prodMk measurable_snd)))))).coe_nnreal_real
  have h5 : Measurable fun p : ((D × (Fin T → (U × G) × Ω)) × U) × G => p.2 - P.shift p.1.1.1 p.1.2 :=
    measurable_snd.sub (h.1.2.2.2.2.1.comp (measurable_fst.fst.fst.prodMk measurable_fst.snd))
  exact Gauss.measurable_hell
    (((h.1.2.2.2.1 j).1.comp (measurable_fst.fst.fst.prodMk h5)).coe_nnreal_real.mul
      (h4.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk h5))))
    (hS.comp (measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.prodMk measurable_snd))).coe_nnreal_real

/-- The error at fixed data. -/
def errorAt (P : Plain T D U G Ω Msg) (j : Fin T) (S : List Msg → D × (Fin T → (U × G) × Ω) × G → ℝ≥0) (d : D) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ u, ∑' tr, ∫⁻ z, P.term j (S tr) tr (((d, x), u), z) ∂P.vol ∂P.key j ∂P.play d

variable [Countable Msg]

theorem measurable_errorAt (h : P.Ok) (j : Fin T) {S : List Msg → D × (Fin T → (U × G) × Ω) × G → ℝ≥0}
    (hS : ∀ tr, Measurable (S tr)) : Measurable (P.errorAt j S) := by
  have := h.1.1.1
  have := h.1.2.2.1
  exact measurable_mean h (g := fun q => ∫⁻ u, ∑' tr, ∫⁻ z, P.term j (S tr) tr ((q, u), z) ∂P.vol ∂P.key j)
    (Measurable.tsum fun tr => (measurable_term h j (hS tr) tr).lintegral_prod_right').lintegral_prod_right'

/-- The error at fixed data, transcript by transcript. -/
theorem errorAt_eq (h : P.Ok) (j : Fin T) {S : List Msg → D × (Fin T → (U × G) × Ω) × G → ℝ≥0}
    (hS : ∀ tr, Measurable (S tr)) (d : D) :
    P.errorAt j S d = ∑' tr, ∫⁻ x, ∫⁻ z, ∫⁻ u, P.term j (S tr) tr (((d, x), u), z) ∂P.key j ∂P.vol ∂P.play d := by
  have := h.1.1.1
  have := h.1.2.2.1
  have hm := fun tr => measurable_term h j (hS tr) tr
  have h1 : ∀ tr, Measurable fun q => ∫⁻ z, P.term j (S tr) tr (q, z) ∂P.vol := fun tr => (hm tr).lintegral_prod_right'
  have e : ∀ tr x, ∫⁻ z, ∫⁻ u, P.term j (S tr) tr (((d, x), u), z) ∂P.key j ∂P.vol =
      ∫⁻ u, ∫⁻ z, P.term j (S tr) tr (((d, x), u), z) ∂P.vol ∂P.key j := fun tr x =>
    lintegral_lintegral_swap ((hm tr).comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)).aemeasurable
  simp_rw [e]
  rw [← lintegral_tsum fun tr => by
    exact ((h1 tr).lintegral_prod_right'.comp (measurable_prodMk_left (x := d))).aemeasurable]
  exact lintegral_congr fun x => lintegral_tsum fun tr => ((h1 tr).comp measurable_prodMk_left).aemeasurable

/-- The bound at fixed data. -/
theorem pass_at (h1 : WeightedMean) (h2 : Reached) (h : P.Ok) {δ x : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : 0 < x)
    (hx1 : 0 < T → x < 1) {S : Fin T → List Msg → D × (Fin T → (U × G) × Ω) × G → ℝ≥0}
    (hS : ∀ j tr, Measurable (S j tr)) (d : D) :
    ∫⁻ y in {y | ∃ tr, P.Passes d y tr}, P.keep d (fun i => P.response d (y i).1) ∂P.play d ≤
      ENNReal.ofReal (1 / (1 - x)) ^ T *
        ∫⁻ z, (∏ j, P.low δ j d (z j)) * P.cap d (∑ j, z j) ∂Measure.pi (fun _ => P.vol) +
      ∑ j, ENNReal.ofReal ((1 + 1 / √δ) ^ 2 / x) * P.errorAt j (S j) d := by
  have := h.1.1.1
  have := h.1.1.2
  have := h.1.2.2.1
  have := h.2.1
  have hf : ∀ i, Measurable (P.piece i d) := fun i => (h.1.2.2.2.1 i).1.comp measurable_prodMk_left
  have hv : Measurable (P.shift d) := h.1.2.2.2.2.1.comp measurable_prodMk_left
  have hk : Measurable (P.keep d) := h.1.2.2.2.2.2.1.comp measurable_prodMk_left
  choose w q hw hw' using fun i => (h2 G U (P.key i) (fun z u => P.piece i d (z - P.shift d u)) δ
    ((hf i).comp (measurable_fst.sub (hv.comp measurable_snd))) hδ hδ1).1
  choose a A hA hE using exists_sides h d
  have hR : Measurable fun (y : Fin T → (U × G) × Ω) i => P.response d (y i).1 :=
    Measurable.of_eval fun i => (measurable_response h).comp (measurable_const.prodMk (measurable_pi_apply i).fst)
  have hb := fun tr i => (One.measurable_dens (key := P.key i) (coins := P.coins i) (hf i) hv (hw i) (hA tr i))
  have hset : {y | ∃ tr, P.Passes d y tr} = ⋃ tr : {tr // a tr}, Set.univ.pi (A tr) := by
    ext y; simp [hE, Set.mem_pi]
  have one : ∀ tr : {tr // a tr}, ∫⁻ y in Set.univ.pi (A tr), P.keep d (fun i => P.response d (y i).1) ∂P.play d ≤
      ∫⁻ z, (∏ i, ENNReal.ofReal (1 / (1 - x)) *
        One.dens (P.key i) (P.coins i) (P.piece i d) (P.shift d) (w i) (A tr i) (z i)) * P.keep d z
          ∂Measure.pi (fun _ => P.vol) + ∑ j, ENNReal.ofReal ((1 + 1 / √δ) ^ 2 / x) *
        ∫⁻ y, ∫⁻ z, ∫⁻ u, P.term j (S j tr) tr (((d, y), u), z) ∂P.key j ∂P.vol ∂P.play d := fun tr => by
    have t := One.one_transcript (coins := P.coins) h1 P.vol hf (fun i => (h.1.2.2.2.1 i).2 d) hv hw hδ
      (fun i z => (hw' i z).1) hx hx1 (hA tr) hk fun j y z => S j tr (d, y, z)
    refine le_trans (le_of_eq ?_) (t.trans_eq ?_)
    · rw [← lintegral_indicator (MeasurableSet.univ_pi (hA tr))]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ Set.univ.pi (A tr)
      · rw [Set.indicator_of_mem hy, prod_eq_one fun i _ => Set.indicator_of_mem (hy i trivial) _, one_mul]; rfl
      · obtain ⟨i, hi⟩ : ∃ i, y i ∉ A tr i := by simpa [Set.mem_pi] using hy
        rw [Set.indicator_of_notMem hy, prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _), zero_mul]
    · congr 1
      refine sum_congr rfl fun j _ => congrArg _ (lintegral_congr fun y => lintegral_congr fun z =>
        lintegral_congr fun u => ?_)
      simp only [term, Parties.density, chance, hE, tr.2, true_and, One.coins_update, Parties.response, sub_add_cancel,
        mul_assoc]
  rw [hset]
  refine ((lintegral_iUnion_le _ _).trans (ENNReal.tsum_le_tsum one)).trans ?_
  rw [ENNReal.tsum_add, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine add_le_add ?_ (sum_le_sum fun j _ => ?_)
  · rw [← lintegral_tsum fun tr => by
      exact ((Finset.measurable_prod _ fun i _ => ((hb _ i).const_mul _).comp (measurable_pi_apply i)).mul
        hk.coe_nnreal_ennreal).aemeasurable,
      ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    refine lintegral_mono fun z => ?_
    simp_rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_assoc]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    refine mul_le_mul_right (mul_le_mul' ?_ (ENNReal.coe_le_coe.2 (h.1.2.2.2.2.2.2.2.1 d z))) _
    refine (One.all_transcripts hf hv (fun i z => (hw' i z).1.1) a hA
      (fun p p' y h h' => ((hE p y).2 h).unique ((hE p' y).2 h')) z).trans_eq (prod_congr rfl fun i _ => ?_)
    exact (hw' i (z i)).2.1.symm
  · rw [ENNReal.tsum_mul_left, errorAt_eq h j (hS j)]
    exact mul_le_mul_right (le_of_eq_of_le (by rfl) (ENNReal.tsum_comp_le_tsum_of_injective (Subtype.val_injective (p := a)) _)) _

end Plain

/-- The bound for plain tests, from the weighted mean and the weights that reach the envelope. -/
theorem plain_of (h1 : WeightedMean) (h2 : Reached) : PlainTests := by
  intro T D U G Ω Msg _ _ _ _ _ _ _ _ P ε δ h hε hk hδ hδ1 hT
  set x := gain ε δ with hxd
  have hx : 0 < x := mul_pos (sqrt_pos.2 hε) (by positivity)
  have hx1 : 0 < T → x < 1 := fun hT0 => by
    have : (1 : ℝ) ≤ T := by exact_mod_cast hT0
    nlinarith
  choose S hS herr using hk
  have := h.1.2.1
  have hp1 : P.pass ≤ 1 := by
    refine (lintegral_mono (g := fun _ => 1) fun d => ?_).trans (by simp)
    have := Plain.prob_play h d
    refine (setLIntegral_le_lintegral _ _).trans ((lintegral_mono (g := fun _ => 1) fun y => ?_).trans (by simp))
    exact ENNReal.coe_le_one_iff.2 ((h.1.2.2.2.2.2.2.2.1 _ _).trans (h.1.2.2.2.2.2.2.2.2 _ _))
  have hl : (1 + 1 / √δ) ^ 2 / x * ε = x := by
    have : (1 + 1 / √δ) ^ 2 * ε = x ^ 2 := by rw [hxd, gain, mul_pow, sq_sqrt hε.le]; ring
    rw [div_mul_eq_mul_div, this]; field_simp
  have hm := fun j => (Plain.measurable_errorAt h j (hS j)).const_mul (ENNReal.ofReal ((1 + 1 / √δ) ^ 2 / x))
  set K := P.kept fun d z => ∏ j, P.low δ j d (z j)
  have main : P.pass ≤ ENNReal.ofReal (1 / (1 - x)) ^ T * K + ENNReal.ofReal (T * x) * P.pass := by
    refine (lintegral_mono (Plain.pass_at h1 h2 h hδ hδ1 hx hx1 hS)).trans ?_
    rw [lintegral_add_right _ (Finset.measurable_sum _ fun j _ => hm j),
      lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top), lintegral_finsetSum _ fun j _ => hm j]
    refine add_le_add_right ((sum_le_sum (g := fun _ => ENNReal.ofReal x * P.pass) fun j _ => ?_).trans_eq ?_) _
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right (herr j) _).trans_eq ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hl]
    · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg T),
        ENNReal.ofReal_natCast, mul_assoc]
  have h3 : ENNReal.ofReal (1 - T * x) * P.pass ≤ ENNReal.ofReal (1 / (1 - x)) ^ T * K := by
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
      ENNReal.sub_mul fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top hp1, one_mul]
    exact tsub_le_iff_right.2 main
  have h4 : ENNReal.ofReal ((1 - x) ^ T) * ENNReal.ofReal (1 / (1 - x)) ^ T = 1 := by
    rcases Nat.eq_zero_or_pos T with rfl | hT0
    · simp
    have : 0 < 1 - x := sub_pos.2 (hx1 hT0)
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_one_div_cancel this.ne',
      one_pow, ENNReal.ofReal_one]
  rw [ENNReal.ofReal_mul (sub_pos.2 hT).le, mul_right_comm, mul_comm]
  exact (mul_le_mul_right h3 _).trans_eq (by rw [← mul_assoc, h4, one_mul])

end LowerBounds.Reject.AnyLaw
