import LowerBounds.Reject.AnyLaw.Shares.Proof.BoundError
import LowerBounds.Reject.AnyLaw.Shares.Proof.BoundPoint
/-! # Weights on the part of the key that the others lack -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Shares
open MeasureTheory ProbabilityTheory Function Finset Real
open LowerBounds.Reject.Gauss (Vec hell)
open LowerBounds.Reject.AnyLaw.Covariance (mul keyDist)
open LowerBounds.Reject.AnyLaw.Shares.Mix (again)
open scoped ENNReal NNReal InnerProductSpace

namespace Bound
variable {T R n M : ℕ} {D Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω] {P : Protocol T R n M D Ω Msg}

instance (ρ : Fin R → ℝ) : IsProbabilityMeasure (keyDist n ρ) := by unfold keyDist; infer_instance

theorem measurable_mul (h : P.Ok) : Measurable fun p : D × Vec R n => mul (P.chal p.1) p.2 :=
  measurable_pi_iff.2 fun rk => Finset.measurable_sum _ fun k _ => ((h.2.1 _ _).comp measurable_fst).mul (by fun_prop)

theorem measurable_blurred (h : P.Ok) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (j : Fin T) :
    Measurable fun p : (D × Vec R n) × Material R n M => P.blurred δ j p.1.1 p.2 p.1.2 := by
  have h1 : Measurable fun p : D × Vec R n => P.low δ j p.1 p.2 :=
    (reached (D × Vec R n) (Vec R n) _ (fun p u => P.piece j p.1 (p.2 - mul (P.chal p.1) u)) δ ((h.1.1.2.2.2.1 j).1.comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.sub ((measurable_mul h).comp
        (measurable_fst.fst.prodMk measurable_snd))))) hδ hδ1).2
  exact (h1.comp (measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.sub ((measurable_along h _).comp
    (measurable_fst.fst.fst.prodMk ((Mix.measurable_again _).comp
      (measurable_fst.snd.prodMk measurable_snd))))))).lintegral_prod_right'

/-- The weight on the new draw `y`, at the response less the shift by the rest of the part. -/
def wt (P : Protocol T R n M D Ω Msg) (d : D) (w : Fin T → Vec R n → Vec R n → ℝ≥0) (z : Fin T → Vec R n) (j : Fin T)
    (E y : Material R n M) : ℝ≥0 :=
  w j (z j - mul (P.chal d) (P.along E (P.part j - P.reach j • P.lack j))) (P.along y (P.reach j • P.lack j))

/-- The product of the weighted densities on one transcript, given the material off the span of the `ω_j`. -/
def tilted (P : Protocol T R n M D Ω Msg) (d : D) (w : Fin T → Vec R n → Vec R n → ℝ≥0)
    (A : Fin T → Set ((Material R n M × Vec R n) × Ω)) (z : Fin T → Vec R n) (E : Material R n M) : ℝ≥0∞ :=
  ∏ j, ∫⁻ u, ∫⁻ y, wt P d w z j (again (Submodule.span ℝ (Set.range P.lack)) E u) y *
    own P d A z j (again (ℝ ∙ P.lack j) (again (Submodule.span ℝ (Set.range P.lack)) E u) y) ∂material R n M ∂material R n M

theorem preserving (h : P.Ok) (j : Fin T) : MeasurePreserving (fun E => P.along E (P.reach j • P.lack j)) (material R n M)
    (keyDist n fun r => P.reach j * P.spread r) := Mix.preserving_along (h.2.2 j).2.1 _ _

variable {w : Fin T → Vec R n → Vec R n → ℝ≥0} {A : Fin T → Set ((Material R n M × Vec R n) × Ω)}

theorem measurable_wt (h : P.Ok) (d : D) (hw : ∀ j, Measurable (uncurry (w j))) (j : Fin T) {Y : Type} [MeasurableSpace Y]
    {z : Y → Fin T → Vec R n} {E y : Y → Material R n M} (hz : Measurable z) (hE : Measurable E) (hy : Measurable y) :
    Measurable fun p => wt P d w (z p) j (E p) (y p) :=
  (hw j).comp (f := fun p => (z p j - mul (P.chal d) (P.along (E p) (P.part j - P.reach j • P.lack j)),
      P.along (y p) (P.reach j • P.lack j)))
    ((((measurable_pi_apply j).comp hz).sub ((measurable_along h _).comp (measurable_const.prodMk hE))).prodMk
      ((preserving h j).measurable.comp hy))

theorem measurable_tilted (h : P.Ok) (d : D) (hw : ∀ j, Measurable (uncurry (w j))) (hA : ∀ i, MeasurableSet (A i)) :
    Measurable fun p : (Fin T → Vec R n) × Material R n M => tilted P d w A p.1 p.2 := by
  refine Finset.measurable_prod _ fun j _ => ?_
  have h1 : Measurable fun q : (((Fin T → Vec R n) × Material R n M) × Material R n M) × Material R n M =>
      again (Submodule.span ℝ (Set.range P.lack)) q.1.1.2 q.1.2 :=
    (Mix.measurable_again _).comp (measurable_fst.fst.snd.prodMk measurable_fst.snd)
  exact ((measurable_wt h d hw j measurable_fst.fst.fst h1 measurable_snd).coe_nnreal_ennreal.mul
    ((measurable_own h d hA j).comp (measurable_fst.fst.fst.prodMk ((Mix.measurable_again _).comp
      (h1.prodMk measurable_snd)))).coe_nnreal_ennreal).lintegral_prod_right'.lintegral_prod_right'

theorem measurable_joint (h : P.Ok) (d : D) (hA : ∀ i, MeasurableSet (A i)) :
    Measurable fun p : (Fin T → Vec R n) × Material R n M => (P.keep d p.1 * ∏ i, own P d A p.1 i p.2 : ℝ≥0) :=
  (h.1.1.2.2.2.2.2.1.comp (measurable_const.prodMk measurable_fst)).mul
    (Finset.measurable_prod _ fun i _ => measurable_own h d hA i)

/-- The chance of one transcript and a kept pass, as an integral over the responses. -/
theorem joint_eq (h : P.Ok) (d : D) (hA : ∀ i, MeasurableSet (A i)) (E : Material R n M) :
    ∫⁻ y in {y | ∀ i, ((share P i E, (y i).1), (y i).2) ∈ A i}, P.keep d (fun i => (y i).1 + P.shift i d E) ∂P.play d =
      ∫⁻ z, (P.keep d z * ∏ i, own P d A z i E : ℝ≥0) ∂Measure.pi fun _ => volume := by
  have : ∀ i, IsProbabilityMeasure (P.coins i) := h.1.2.1
  have t := Fixed.transfer_all (coins := P.coins) (f := fun i => P.piece i d) volume
    (fun i => (h.1.1.2.2.2.1 i).1.comp measurable_prodMk_left) (fun i => (h.1.1.2.2.2.1 i).2 d) hA (share P · E)
    (P.shift · d E) (g := fun z => P.keep d z) (h.1.1.2.2.2.2.2.1.comp measurable_prodMk_left).coe_nnreal_ennreal
  refine Eq.trans ?_ (t.trans (lintegral_congr fun z => by
    rw [ENNReal.coe_mul, ENNReal.ofNNReal_finsetProd, mul_comm]; rfl))
  rw [← lintegral_indicator (by
    rw [Set.ofPred_forall]; exact MeasurableSet.iInter fun i => (by fun_prop : Measurable fun y : Fin T → Vec R n × Ω =>
      ((share P i E, (y i).1), (y i).2)) (hA i))]
  refine lintegral_congr fun y => ?_
  by_cases hy : ∀ i, ((share P i E, (y i).1), (y i).2) ∈ A i
  · rw [Set.indicator_of_mem (by exact hy), prod_eq_one fun i _ => Set.indicator_of_mem (hy i) _, one_mul]
  · obtain ⟨i, hi⟩ := not_forall.1 hy
    rw [Set.indicator_of_notMem (by exact hy), prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _), zero_mul]

/-- One transcript. -/
theorem one_transcript (h : P.Ok) {δ x η lam : ℝ} (hδ : 0 < δ) (hx : 0 < T → 0 < x ∧ x < 1) (hx0 : 0 ≤ x) (hη : 0 < η)
    (hη1 : η < 1) (h0 : 0 < lam) (hgap : P.Gap lam) (d : D) (hw : ∀ j, Measurable (uncurry (w j)))
    (hw1 : ∀ j z, Weight (keyDist n fun r => P.reach j * P.spread r) δ (w j z)) {tr : List Msg}
    (hA : ∀ i, MeasurableSet (A i)) (hE : ∀ x, P.talk.Passes d x tr ↔ ∀ i, x i ∈ A i)
    {S : Fin T → D × Material R n M × (Fin T → Vec R n × Ω) × Vec R n → ℝ≥0} (hS : ∀ j, Measurable (S j)) :
    ∫⁻ E, ∫⁻ z, (P.keep d z * ∏ i, own P d A z i E : ℝ≥0) ∂Measure.pi (fun _ => volume) ∂material R n M ≤
      ∫⁻ z, ENNReal.ofReal (((1 + η) / (1 - η)) ^ (2 * T) / (1 - x) ^ T) * P.keep d z *
          ∫⁻ E, tilted P d w A z E ∂material R n M ∂Measure.pi (fun _ => volume) +
        ∑ j, ENNReal.ofReal ((1 + T * (T + 1) / η ^ 2) / 2 / lam + T * ((1 + 1 / √δ) ^ 2 / x) / (1 - η) ^ 2 / 2) *
          (2 * ∫⁻ y, ∫⁻ z, ∫⁻ E, term P j (S j) tr (((d, y), E), z) ∂material R n M ∂volume ∂P.play d) := by
  have := prob_play h d
  have mF := measurable_joint h d hA
  have swap := lintegral_lintegral_swap (μ := Measure.pi fun _ => volume) (ν := material R n M)
    (f := fun z E => ((P.keep d z * ∏ i, own P d A z i E : ℝ≥0) : ℝ≥0∞)) mF.coe_nnreal_ennreal.aemeasurable
  have fin : ∫⁻ z, ∫⁻ E, (P.keep d z * ∏ i, own P d A z i E : ℝ≥0) ∂material R n M ∂Measure.pi (fun _ => volume) ≠ ∞ := by
    rw [swap]
    refine ne_top_of_le_ne_top (by simp) (lintegral_mono (g := fun _ => 1) fun E => ?_)
    rw [← joint_eq h d hA]
    refine (setLIntegral_le_lintegral _ _).trans ((lintegral_mono (g := fun _ => 1) fun y => ?_).trans (by simp))
    exact ENNReal.coe_le_one_iff.2 ((h.1.1.2.2.2.2.2.2.2.1 _ _).trans (h.1.1.2.2.2.2.2.2.2.2 _ _))
  have hwt : ∀ z j E, Weight (material R n M) δ (wt P d w z j E) := fun z j E =>
    ⟨measurable_wt h d hw j measurable_const measurable_const measurable_id, fun _ => (hw1 j _).2.1 _,
      ((preserving h j).lintegral_comp (hw1 j _).1.coe_nnreal_ennreal).trans (hw1 j _).2.2⟩
  have mY : ∀ j, Measurable fun z => ∫⁻ E, ∫⁻ y, ENNReal.ofReal ((√((P.keep d z * ∏ i, own P d A z i E : ℝ≥0) : ℝ) -
      √((P.keep d z * ∏ i, own P d A z i (again (ℝ ∙ P.lack j) E y) : ℝ≥0) : ℝ)) ^ 2) ∂material R n M ∂material R n M := fun j => by
    have h1 := mF.coe_nnreal_real.sqrt
    have h2 : Measurable fun q : ((Fin T → Vec R n) × Material R n M) × Material R n M =>
        (q.1.1, again (ℝ ∙ P.lack j) q.1.2 q.2) :=
      measurable_fst.fst.prodMk ((Mix.measurable_again _).comp (measurable_fst.snd.prodMk measurable_snd))
    exact (((h1.comp measurable_fst).sub (h1.comp h2)).pow_const 2).ennreal_ofReal.lintegral_prod_right'.lintegral_prod_right'
  rw [← swap]
  refine (lintegral_mono_ae ((ae_lt_top mF.coe_nnreal_ennreal.lintegral_prod_right' fin).mono fun z hz =>
    Mix.at_point (N := own P d A z) (w := wt P d w z) (fun j => (h.2.2 j).2.1) h0 hgap
      (fun i => (measurable_own h d hA i).comp measurable_prodMk_left) (own_again h d _ z) _
      (fun j => measurable_wt h d hw j measurable_const measurable_fst measurable_snd) (hwt z) hδ hx hx0 hη hη1 hz.ne)).trans ?_
  rw [lintegral_add_right _ ((Finset.measurable_sum _ fun j _ => mY j).const_mul _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun j _ => mY j, mul_sum]
  exact add_le_add_right (sum_le_sum fun j _ => mul_le_mul_right (moved_le h d hA hE j (hS j)) _) _

theorem measurable_shift (h : P.Ok) (d : D) (i : Fin T) : Measurable (P.shift i d) :=
  (measurable_along h (P.part i)).comp (measurable_prodMk_left (x := d))

theorem measurable_again (U : Submodule ℝ (Space M)) {Y : Type} [MeasurableSpace Y] {E E' : Y → Material R n M}
    (hE : Measurable E) (hE' : Measurable E') : Measurable fun y => again U (E y) (E' y) :=
  (Mix.measurable_again U).comp (hE.prodMk hE')

/-- All transcripts share one total. -/
theorem all_le (h : P.Ok) (d : D) {δ : ℝ} (hw : ∀ j, Measurable (uncurry (w j)))
    (hw1 : ∀ j z, P.low δ j d z = ∫⁻ u, w j z u * P.piece j d (z - mul (P.chal d) u) ∂keyDist n fun r => P.reach j * P.spread r)
    {V : Type} [Countable V] (a : V → Prop) {A : V → Fin T → Set ((Material R n M × Vec R n) × Ω)}
    (hA : ∀ p i, MeasurableSet (A p i)) (hdis : ∀ p p' (y : Fin T → (Material R n M × Vec R n) × Ω),
      (a p ∧ ∀ i, y i ∈ A p i) → (a p' ∧ ∀ i, y i ∈ A p' i) → p = p') (z : Fin T → Vec R n) (E : Material R n M) :
    ∑' p : {p // a p}, tilted P d w (A p) z E ≤ ∏ j, P.blurred δ j d E (z j) := by
  have : ∀ i, IsProbabilityMeasure (P.coins i) := h.1.2.1
  have hf : ∀ i, Measurable (P.piece i d) := fun i => (h.1.1.2.2.2.1 i).1.comp measurable_prodMk_left
  set W := Submodule.span ℝ (Set.range P.lack)
  have h0 : Measurable fun q : Material R n M × Material R n M => again W E q.1 :=
    measurable_again W measurable_const measurable_fst
  have h1 : ∀ j, Measurable fun q : Material R n M × Material R n M => again (ℝ ∙ P.lack j) (again W E q.1) q.2 := fun j =>
    measurable_again _ h0 measurable_snd
  have h2 : ∀ j, Measurable fun q : Material R n M × Material R n M =>
      z j - P.shift j d (again (ℝ ∙ P.lack j) (again W E q.1) q.2) := fun j =>
    Measurable.const_sub (Measurable.fun_comp (measurable_shift h d j) (h1 j)) (z j)
  have h3 : ∀ j, Measurable fun q : Material R n M × Material R n M => (wt P d w z j (again W E q.1) q.2 : ℝ≥0∞) *
      P.piece j d (z j - P.shift j d (again (ℝ ∙ P.lack j) (again W E q.1) q.2)) := fun j =>
    (measurable_wt h d hw j measurable_const h0 measurable_snd).coe_nnreal_ennreal.mul ((hf j).comp (h2 j)).coe_nnreal_ennreal
  have h4 : ∀ j, Measurable fun q : (Material R n M × Material R n M) × Ω =>
      ((share P j (again (ℝ ∙ P.lack j) (again W E q.1.1) q.1.2),
        z j - P.shift j d (again (ℝ ∙ P.lack j) (again W E q.1.1) q.1.2)), q.2) := fun j =>
    ((((measurable_share P j).comp (h1 j)).prodMk (h2 j)).comp measurable_fst).prodMk measurable_snd
  have h7 : ∀ j, Measurable fun q : (Material R n M × Material R n M) × Ω => (wt P d w z j (again W E q.1.1) q.1.2 : ℝ≥0∞) *
      P.piece j d (z j - P.shift j d (again (ℝ ∙ P.lack j) (again W E q.1.1) q.1.2)) := fun j => (h3 j).comp measurable_fst
  have t := Fixed.all_transcripts (fun j => ((material R n M).prod (material R n M)).prod (P.coins j)) h7 h4 a hA hdis
  refine le_trans (le_of_eq (tsum_congr fun tr => prod_congr rfl fun j _ => ?_)) (t.trans_eq (prod_congr rfl fun j _ => ?_))
  · have h6 : Measurable fun q : (Material R n M × Material R n M) × Ω =>
        (A tr j).indicator (1 : (Material R n M × Vec R n) × Ω → ℝ≥0∞)
        ((share P j (again (ℝ ∙ P.lack j) (again W E q.1.1) q.1.2),
          z j - P.shift j d (again (ℝ ∙ P.lack j) (again W E q.1.1) q.1.2)), q.2) :=
      (measurable_one.indicator (hA tr j)).comp (h4 j)
    have h5 := Measurable.fun_mul (h7 j) h6
    rw [lintegral_prod _ h5.aemeasurable, lintegral_prod _ h5.lintegral_prod_right'.aemeasurable]
    refine lintegral_congr fun u => lintegral_congr fun y => ?_
    rw [own, Fixed.coe_dens, One.side_eq (hA tr j), ← mul_assoc]
    exact (lintegral_const_mul _ (h6.comp (measurable_prodMk_left (x := (u, y))))).symm
  · rw [lintegral_prod _ (h7 j).aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    rw [lintegral_prod _ (h3 j).aemeasurable]
    refine lintegral_congr fun u => ?_
    refine Eq.trans ?_ (hw1 j _).symm
    rw [← (preserving h j).lintegral_comp (by
      exact ((hw j).comp measurable_prodMk_left).coe_nnreal_ennreal.mul ((hf j).comp
        (measurable_const.sub ((measurable_mul h).comp measurable_prodMk_left))).coe_nnreal_ennreal)]
    refine lintegral_congr fun y => ?_
    rw [shift_self h, ← sub_sub]
    rfl

end Bound

end LowerBounds.Reject.AnyLaw.Shares
