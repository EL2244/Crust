import LowerBounds.Reject.AnyLaw.Shares.Proof.BoundMix
import LowerBounds.Reject.AnyLaw.Shares.Proof.BoundFixed
import LowerBounds.Reject.AnyLaw.Proof.Plain
import LowerBounds.Reject.Checked.Proof.Joint
/-! # What a new draw along `ω_j` changes, and how the error bounds it -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Shares.Bound
open MeasureTheory ProbabilityTheory Function Finset Real
open LowerBounds.Reject.Gauss (Vec hell)
open LowerBounds.Reject.AnyLaw.Covariance (mul)
open LowerBounds.Reject.AnyLaw.Shares.Mix (again)
open LowerBounds.Reject.Masked (mix)
open scoped ENNReal NNReal InnerProductSpace

variable {T R n M : ℕ} {D Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω] {P : Protocol T R n M D Ω Msg}

/-- What signer `i` holds of the material. -/
def share (P : Protocol T R n M D Ω Msg) (i : Fin T) (E : Material R n M) : Material R n M :=
  fun rk => (P.holds i).starProjection (E rk)

/-- The material off `ω_j`. -/
def off (P : Protocol T R n M D Ω Msg) (j : Fin T) (E : Material R n M) : Material R n M :=
  fun rk => E rk - ⟪P.lack j, E rk⟫_ℝ • P.lack j

theorem mix_eq {ω : Space M} (h : ‖ω‖ = 1) (x y : Space M) : mix (ℝ ∙ ω) x y = x - ⟪ω, x⟫_ℝ • ω + ⟪ω, y⟫_ℝ • ω := by
  rw [mix, Submodule.starProjection_unit_singleton ℝ h, Submodule.starProjection_unit_singleton ℝ h]

theorem share_again (h : P.Ok) {j i : Fin T} (hi : i ≠ j) (E y : Material R n M) :
    share P i (again (ℝ ∙ P.lack j) E y) = share P i E := by
  funext rk
  have : (P.holds i).starProjection (P.lack j) = 0 := (Submodule.starProjection_apply_eq_zero_iff _).2 ((h.2.2 j).2.2 i hi)
  simp only [share, again, mix_eq (h.2.2 j).2.1, map_add, map_sub, map_smul, this, smul_zero, sub_zero, add_zero]

theorem off_again (h : P.Ok) (j : Fin T) (E y : Material R n M) : off P j (again (ℝ ∙ P.lack j) E y) = off P j E := by
  funext rk
  simp only [off, again, mix_eq (h.2.2 j).2.1, inner_add_right, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, (h.2.2 j).2.1]
  module

theorem shift_again (h : P.Ok) {j i : Fin T} (hi : i ≠ j) (d : D) (E y : Material R n M) :
    P.shift i d (again (ℝ ∙ P.lack j) E y) = P.shift i d E := by
  have : ⟪P.part i, P.lack j⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal (h.2.2 i).1 ((h.2.2 j).2.2 i hi)
  unfold Protocol.shift
  congr 1
  funext rk
  simp only [Protocol.along, again, mix_eq (h.2.2 j).2.1, inner_add_right, inner_sub_right, real_inner_smul_right, this]
  ring

theorem shift_self (h : P.Ok) (j : Fin T) (d : D) (E y : Material R n M) : P.shift j d (again (ℝ ∙ P.lack j) E y) =
    mul (P.chal d) (P.along E (P.part j - P.reach j • P.lack j)) + mul (P.chal d) (P.along y (P.reach j • P.lack j)) := by
  funext rk
  simp only [Protocol.shift, mul, Pi.add_apply, ← sum_add_distrib, Protocol.along, again, mix_eq (h.2.2 j).2.1,
    inner_add_right, inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left, Protocol.reach]
  exact sum_congr rfl fun _ _ => by ring

theorem measurable_share (P : Protocol T R n M D Ω Msg) (i : Fin T) : Measurable (share P i) := by
  unfold share; fun_prop

theorem measurable_along (h : P.Ok) (x : Space M) :
    Measurable fun p : D × Material R n M => mul (P.chal p.1) (P.along p.2 x) :=
  measurable_pi_iff.2 fun rk => Finset.measurable_sum _ fun k _ => ((h.2.1 _ _).comp measurable_fst).mul (by
    unfold Protocol.along; fun_prop)

theorem prob_piece (h : P.Ok) (i : Fin T) (d : D) : IsProbabilityMeasure (P.talk.pieceDist i d) :=
  ⟨by simpa [Parties.pieceDist] using (h.1.1.2.2.2.1 i).2 d⟩

theorem prob_play (h : P.Ok) (d : D) : IsProbabilityMeasure (P.play d) := by
  have : ∀ i, IsProbabilityMeasure (P.coins i) := h.1.2.1
  have := fun i => prob_piece h i d
  unfold Protocol.play; infer_instance

/-- A mean over pieces and coins is measurable in the data. -/
theorem measurable_mean (h : P.Ok) {g : D × (Fin T → Vec R n × Ω) → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun d => ∫⁻ x, g (d, x) ∂P.play d := by
  have : ∀ i, IsProbabilityMeasure (P.coins i) := h.1.2.1
  have hm : Measurable fun (x : Fin T → (Material R n M × Vec R n) × Ω) i => ((x i).1.2, (x i).2) := by fun_prop
  have e : ∀ d, ∫⁻ x, g (d, x) ∂P.play d = ∫⁻ x, g (d, fun i => ((x i).1.2, (x i).2)) ∂P.talk.play d := fun d => by
    have := fun i => prob_piece h i d
    have pr : MeasurePreserving (fun (x : Fin T → (Material R n M × Vec R n) × Ω) i => ((x i).1.2, (x i).2))
        (P.talk.play d) (P.play d) :=
      measurePreserving_pi (f := fun _ (s : (Material R n M × Vec R n) × Ω) => (s.1.2, s.2))
        (fun i => ((material R n M).prod (P.talk.pieceDist i d)).prod (P.coins i)) _ fun i =>
          measurePreserving_snd.prod (MeasurePreserving.id _)
    exact (pr.lintegral_comp (hg.comp measurable_prodMk_left)).symm
  simp_rw [e]
  exact Plain.measurable_mean h.1 (hg.comp (measurable_fst.prodMk (hm.comp measurable_snd)))

theorem measurableSet_passes (h : P.Ok) (tr : List Msg) :
    MeasurableSet {p : D × Material R n M × (Fin T → Vec R n × Ω) | P.Passes p.1 p.2.1 p.2.2 tr} := by
  have : Measurable fun (p : D × Material R n M × (Fin T → Vec R n × Ω)) i => ((share P i p.2.1, (p.2.2 i).1), (p.2.2 i).2) :=
    Measurable.of_eval fun i => (((measurable_share P i).comp measurable_snd.fst).prodMk (by fun_prop)).prodMk (by fun_prop)
  exact (measurable_fst.prodMk this) (Plain.measurableSet_passes h.1 tr)

theorem measurable_density (h : P.Ok) (j : Fin T) (tr : List Msg) :
    Measurable fun p : ((D × (Fin T → Vec R n × Ω)) × Material R n M) × Vec R n => P.density j p.1.1.1 p.1.2 p.1.1.2 tr p.2 := by
  have : IsProbabilityMeasure (P.coins j) := h.1.2.1 j
  have hs : ∀ i, Measurable fun p : ((D × (Fin T → Vec R n × Ω)) × Material R n M) × Vec R n => P.shift i p.1.1.1 p.1.2 :=
    fun i => (measurable_along h _).comp (measurable_fst.fst.fst.prodMk measurable_fst.snd)
  have h5 := measurable_snd.sub (hs j)
  have h1 : Measurable fun q : (((D × (Fin T → Vec R n × Ω)) × Material R n M) × Vec R n) × Ω =>
      update q.1.1.1.2 j (q.1.2 - P.shift j q.1.1.1.1 q.1.1.2, q.2) :=
    measurable_update'.comp (measurable_fst.fst.fst.snd.prodMk ((h5.comp measurable_fst).prodMk measurable_snd))
  have h2 := measurable_measure_prodMk_left (ν := P.coins j)
    ((measurable_fst.fst.fst.fst.prodMk (measurable_fst.fst.snd.prodMk h1)) (measurableSet_passes h tr))
  have h3 : Measurable fun (p : ((D × (Fin T → Vec R n × Ω)) × Material R n M) × Vec R n) i =>
      (p.1.1.2 i).1 + P.shift i p.1.1.1 p.1.2 := Measurable.of_eval fun i => Measurable.add (by fun_prop) (hs i)
  exact ((h.1.1.2.2.2.1 j).1.comp (measurable_fst.fst.fst.prodMk h5)).coe_nnreal_real.mul (h2.ennreal_toReal.mul
    (h.1.1.2.2.2.2.2.1.comp (measurable_fst.fst.fst.prodMk
      (measurable_update'.comp (h3.prodMk measurable_snd)))).coe_nnreal_real)

/-- The integrand of the error. -/
def term (P : Protocol T R n M D Ω Msg) (j : Fin T) (S : D × Material R n M × (Fin T → Vec R n × Ω) × Vec R n → ℝ≥0)
    (tr : List Msg) (p : ((D × (Fin T → Vec R n × Ω)) × Material R n M) × Vec R n) : ℝ≥0∞ :=
  ENNReal.ofReal (hell (P.density j p.1.1.1 p.1.2 p.1.1.2 tr p.2) (S (p.1.1.1, off P j p.1.2, p.1.1.2, p.2)))

theorem measurable_term (h : P.Ok) (j : Fin T) {S : D × Material R n M × (Fin T → Vec R n × Ω) × Vec R n → ℝ≥0}
    (hS : Measurable S) (tr : List Msg) : Measurable (term P j S tr) := by
  have ho : Measurable (off P j) := by unfold off; fun_prop
  exact Gauss.measurable_hell (measurable_density h j tr) (hS.comp (measurable_fst.fst.fst.prodMk
    ((ho.comp measurable_fst.snd).prodMk (measurable_fst.fst.snd.prodMk measurable_snd)))).coe_nnreal_real

/-- The error at fixed data. -/
def errorAt (P : Protocol T R n M D Ω Msg) (j : Fin T)
    (S : List Msg → D × Material R n M × (Fin T → Vec R n × Ω) × Vec R n → ℝ≥0) (d : D) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ E, ∑' tr, ∫⁻ z, term P j (S tr) tr (((d, x), E), z) ∂volume ∂material R n M ∂P.play d

/-- The density of signer `i`'s response on its side of a transcript. -/
def own (P : Protocol T R n M D Ω Msg) (d : D) (A : Fin T → Set ((Material R n M × Vec R n) × Ω)) (z : Fin T → Vec R n)
    (i : Fin T) (E : Material R n M) : ℝ≥0 :=
  Fixed.dens (P.coins i) (P.piece i d) (A i) (share P i E) (P.shift i d E) (z i)

theorem measurable_own (h : P.Ok) (d : D) {A : Fin T → Set ((Material R n M × Vec R n) × Ω)} (hA : ∀ i, MeasurableSet (A i))
    (i : Fin T) : Measurable fun p : (Fin T → Vec R n) × Material R n M => own P d A p.1 i p.2 := by
  have : IsProbabilityMeasure (P.coins i) := h.1.2.1 i
  exact Fixed.measurable_dens _ ((h.1.1.2.2.2.1 i).1.comp measurable_prodMk_left) (hA i)
    ((measurable_share P i).comp measurable_snd) ((measurable_along h _).comp (measurable_const.prodMk measurable_snd))
    ((measurable_pi_apply i).comp measurable_fst)

theorem own_again (h : P.Ok) (d : D) (A : Fin T → Set ((Material R n M × Vec R n) × Ω)) (z : Fin T → Vec R n) (j i : Fin T)
    (hi : i ≠ j) (E y : Material R n M) : own P d A z i (again (ℝ ∙ P.lack j) E y) = own P d A z i E := by
  rw [own, share_again h hi, shift_again h hi, own]

theorem density_eq (d : D) {tr : List Msg} {A : Fin T → Set ((Material R n M × Vec R n) × Ω)}
    (hE : ∀ x, P.talk.Passes d x tr ↔ ∀ i, x i ∈ A i) (j : Fin T) (E : Material R n M) (x : Fin T → Vec R n × Ω) (t : Vec R n) :
    P.density j d E x tr t = (One.others A j (fun i => ((share P i E, (x i).1), (x i).2)) *
      P.keep d (update (fun i => (x i).1 + P.shift i d E) j t) : ℝ≥0) *
        Fixed.dens (P.coins j) (P.piece j d) (A j) (share P j E) (P.shift j d E) t := by
  have e : ∀ s : Vec R n × Ω, (fun i => ((fun rk => (P.holds i).starProjection (E rk), (update x j s i).1), (update x j s i).2)) =
      update (fun i => ((share P i E, (x i).1), (x i).2)) j ((share P j E, s.1), s.2) := fun s => by
    funext i
    by_cases hi : i = j
    · subst hi; simp only [update_self]; rfl
    · simp only [update_of_ne hi]; rfl
  simp only [Protocol.density, Protocol.Passes, e, hE, One.coins_update, Fixed.dens, NNReal.coe_mul, ENNReal.toReal]
  ring

/-- On one transcript, a new draw along `ω_j` moves the root of the joint density by at most twice the error there. -/
theorem moved_le (h : P.Ok) (d : D) {tr : List Msg} {A : Fin T → Set ((Material R n M × Vec R n) × Ω)}
    (hA : ∀ i, MeasurableSet (A i)) (hE : ∀ x, P.talk.Passes d x tr ↔ ∀ i, x i ∈ A i) (j : Fin T)
    {S : D × Material R n M × (Fin T → Vec R n × Ω) × Vec R n → ℝ≥0} (hS : Measurable S) :
    ∫⁻ z, ∫⁻ E, ∫⁻ y, ENNReal.ofReal ((√((P.keep d z * ∏ i, own P d A z i E : ℝ≥0) : ℝ) -
        √((P.keep d z * ∏ i, own P d A z i (again (ℝ ∙ P.lack j) E y) : ℝ≥0) : ℝ)) ^ 2)
          ∂material R n M ∂material R n M ∂Measure.pi (fun _ => volume) ≤
      2 * ∫⁻ x, ∫⁻ z, ∫⁻ E, term P j S tr (((d, x), E), z) ∂material R n M ∂volume ∂P.play d := by
  have : ∀ i, IsProbabilityMeasure (P.coins i) := h.1.2.1
  have := prob_play h d
  have hf : ∀ i, Measurable (P.piece i d) := fun i => (h.1.1.2.2.2.1 i).1.comp measurable_prodMk_left
  have hk : Measurable (P.keep d) := h.1.1.2.2.2.2.2.1.comp measurable_prodMk_left
  have ha := Mix.measurable_again (R := R) (n := n) (ℝ ∙ P.lack j)
  have mF : Measurable fun p : (Fin T → Vec R n) × Material R n M => √((P.keep d p.1 * ∏ i, own P d A p.1 i p.2 : ℝ≥0) : ℝ) :=
    ((hk.comp measurable_fst).mul (Finset.measurable_prod _ fun i _ => measurable_own h d hA i)).coe_nnreal_real.sqrt
  have mΦ : Measurable fun q : ((Fin T → Vec R n) × Material R n M) × Material R n M =>
      ENNReal.ofReal ((√((P.keep d q.1.1 * ∏ i, own P d A q.1.1 i q.1.2 : ℝ≥0) : ℝ) -
        √((P.keep d q.1.1 * ∏ i, own P d A q.1.1 i (again (ℝ ∙ P.lack j) q.1.2 q.2) : ℝ≥0) : ℝ)) ^ 2) :=
    (((mF.comp measurable_fst).sub (mF.comp (measurable_fst.fst.prodMk
      (ha.comp (measurable_fst.snd.prodMk measurable_snd))))).pow_const 2).ennreal_ofReal
  have mD : Measurable fun p : ((Fin T → Vec R n × Ω) × Material R n M) × Vec R n => √(P.density j d p.1.2 p.1.1 tr p.2) :=
    ((measurable_density h j tr).comp (((measurable_const.prodMk measurable_fst.fst).prodMk measurable_fst.snd).prodMk
      measurable_snd)).sqrt
  rw [lintegral_lintegral_swap (by exact mΦ.lintegral_prod_right'.aemeasurable)]
  have e1 : ∀ E, ∫⁻ z, ∫⁻ y, ENNReal.ofReal ((√((P.keep d z * ∏ i, own P d A z i E : ℝ≥0) : ℝ) -
        √((P.keep d z * ∏ i, own P d A z i (again (ℝ ∙ P.lack j) E y) : ℝ≥0) : ℝ)) ^ 2)
          ∂material R n M ∂Measure.pi (fun _ => volume) =
      ∫⁻ y, ∫⁻ x, ∫⁻ t, ENNReal.ofReal ((√(P.density j d E x tr t) - √(P.density j d (again (ℝ ∙ P.lack j) E y) x tr t)) ^ 2)
        ∂volume ∂P.play d ∂material R n M := fun E => by
    rw [lintegral_lintegral_swap (by
      exact (mΦ.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable)]
    refine lintegral_congr fun y => ?_
    have md := fun E => Fixed.measurable_dens (P.coins j) (hf j) (hA j) (c := fun _ => share P j E)
      (v := fun _ => P.shift j d E) measurable_const measurable_const measurable_id
    have t := Fixed.excess (coins := P.coins) volume hf (fun i => (h.1.1.2.2.2.1 i).2 d) hA (share P · E) (P.shift · d E)
      hk.coe_nnreal_ennreal j (Gauss.measurable_hell (md E).coe_nnreal_real
        (md (again (ℝ ∙ P.lack j) E y)).coe_nnreal_real)
    refine Eq.trans (lintegral_congr fun z => ?_) (t.trans (lintegral_congr fun x => lintegral_congr fun t => ?_))
    · rw [← prod_erase_mul _ _ (mem_univ j), ← prod_erase_mul _ _ (mem_univ j),
        prod_congr rfl fun i hi => own_again h d A z j i (ne_of_mem_erase hi) E y, ← mul_assoc, ← mul_assoc, NNReal.coe_mul,
        NNReal.coe_mul _ (own _ _ _ _ _ _)]
      refine (congrArg _ (Checked.hell_mul (NNReal.coe_nonneg _) _ _)).trans ?_
      rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul, ENNReal.ofNNReal_finsetProd]
      simp only [own, id]
      ring
    · have e2 : One.others A j (fun i => ((share P i (again (ℝ ∙ P.lack j) E y), (x i).1), (x i).2)) =
          One.others A j (fun i => ((share P i E, (x i).1), (x i).2)) := by
        unfold One.others
        congr 1
        exact propext (forall₂_congr fun i hi => by simp only [share_again h hi])
      have e3 : update (fun i => (x i).1 + P.shift i d (again (ℝ ∙ P.lack j) E y)) j t =
          update (fun i => (x i).1 + P.shift i d E) j t := by
        funext i
        by_cases hi : i = j
        · subst hi; simp only [update_self]
        · simp only [update_of_ne hi, shift_again h hi]
      rw [density_eq d hE, density_eq d hE, e2, e3]
      refine Eq.trans ?_ (congrArg _ (Checked.hell_mul (NNReal.coe_nonneg _) _ _)).symm
      rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]
      rfl
  simp_rw [e1]
  rw [Fixed.swap_pairs _ _ _ _ (by
    exact (((mD.comp ((measurable_snd.fst.prodMk measurable_fst.fst).prodMk measurable_snd.snd)).sub (mD.comp
      ((measurable_snd.fst.prodMk (ha.comp measurable_fst)).prodMk measurable_snd.snd))).pow_const 2).ennreal_ofReal),
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine lintegral_mono fun x => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine lintegral_mono fun t => ?_
  have ho : Measurable (off P j) := by unfold off; fun_prop
  exact Fixed.redraw_le _ (Mix.preserving_again _) (Mix.again_again _) (h := fun E => √(P.density j d E x tr t))
    (s := fun E => √(S (d, off P j E, x, t) : ℝ)) (mD.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const))
    (hS.comp (measurable_const.prodMk (ho.prodMk measurable_const))).coe_nnreal_real.sqrt fun u y => by rw [off_again h]

end LowerBounds.Reject.AnyLaw.Shares.Bound
