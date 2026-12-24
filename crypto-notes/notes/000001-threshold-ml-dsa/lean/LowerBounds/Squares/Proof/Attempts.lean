import LowerBounds.Squares.Proof.Tail

/-!
# Many attempts as one mixture

A label is the shown values with the set of passes. The coordinates of failed attempts carry no centre. On short
shifts, the mixture and the real experiment give the same mean to each function that reads passes alone.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace LowerBounds.Squares

open MeasureTheory ProbabilityTheory Classical
open scoped ENNReal NNReal

/-- The data of many attempts. -/
structure Data (J n Run View : Type) [MeasurableSpace Run] where
  P : Measure Run
  shown : Run → View
  x : Run → J → n → ℝ
  (a b c s : n → ℝ≥0)
  h : ℝ≥0
  (p B : ℝ)

namespace Data

variable {J n Run View : Type} [Fintype J] [Fintype n] [Fintype Run] [Fintype View] [MeasurableSpace Run]
  [DiscreteMeasurableSpace Run] [MeasurableSpace View] [DiscreteMeasurableSpace View] (D : Data J n Run View)

/-- The standing hypotheses. -/
structure Good : Prop where
  ha : ∀ i, 0 < D.a i
  hb : ∀ i, 0 < D.b i
  hc : ∀ i, D.a i + D.b i = D.c i
  hh : 0 < D.h
  hs : ∀ i, D.s i = D.h * D.a i ^ 2 / D.c i
  hp : 0 ≤ D.p
  test : ∀ r j ν, relSq D.a ν ≤ D.B ^ 2 → D.p * Real.exp (logRatio D.a (D.x r j) ν) ≤ 1

def short : Set (n → ℝ) := {v | relSq D.a v ≤ D.B ^ 2}
def coef (r : Run) (j : J) (t : Bool) (v : n → ℝ) : ℝ :=
  if t then D.p * Real.exp (logRatio D.a (D.x r j) v) else 1 - D.p * Real.exp (logRatio D.a (D.x r j) v)
def fail (r : Run) (j : J) : ℝ := ∫ v, D.short.indicator (D.coef r j false) v ∂normal D.s
def aL (l : View × (J → Bool)) (q : J × n) : ℝ≥0 := if l.2 q.1 then D.a q.2 else 0
def bL (l : View × (J → Bool)) (q : J × n) : ℝ≥0 := if l.2 q.1 then D.b q.2 else D.c q.2
def cL (q : J × n) : ℝ≥0 := D.c q.2
def yL (r : Run × (J → Bool)) : J × n → ℝ := Function.uncurry (keep r.2 (D.x r.1))
def tag (r : Run × (J → Bool)) : View × (J → Bool) := (D.shown r.1, r.2)
def W (r : Run × (J → Bool)) : ℝ := D.P.real {r.1} * ∏ j, if r.2 j then D.p else D.fail r.1 j
def backF (ν : J → n → ℝ) (q : J × n) : ℝ := back D.a D.c (ν q.1) q.2
def fwd (w : J × n → ℝ) (j : J) (i : n) : ℝ := -(D.a i / D.c i) * w (j, i)
def prior : Measure (J → n → ℝ) := Measure.pi fun _ => normal D.s
def allShort : Set (J → n → ℝ) := Set.univ.pi fun _ => D.short
def Q : Measure (((View × (J → Bool)) × (J × n → ℝ)) × (J × n → ℝ)) :=
  pieceDist (noise D.cL) Measure.count (dens D.W D.tag D.yL D.bL D.cL) 1 D.h 0
def passShort (q : ((View × (J → Bool)) × (J × n → ℝ)) × (J × n → ℝ)) : Prop :=
  ∀ j, q.1.1.2 j → D.fwd q.2 j ∈ D.short
/-- The label and the responses in a view. -/
def read (o : View × (J → Bool × (n → ℝ))) : (View × (J → Bool)) × (J × n → ℝ) :=
  ((o.1, fun j => (o.2 j).1), fun q => (o.2 q.1).2 q.2)
/-- Sets the coordinates of failed attempts to zero. -/
def mask (Λ : J → Bool) (z : J × n → ℝ) (q : J × n) : ℝ := if Λ q.1 then z q else 0

instance : IsProbabilityMeasure D.prior := by unfold prior; infer_instance

lemma measurableSet_short : MeasurableSet D.short := measurableSet_le (by fun_prop) measurable_const
lemma measurableSet_allShort : MeasurableSet D.allShort := MeasurableSet.univ_pi fun _ => D.measurableSet_short
@[fun_prop] lemma measurable_coef (r j t) : Measurable (D.coef r j t) := by unfold coef; split_ifs <;> fun_prop
@[fun_prop] lemma measurable_backF : Measurable D.backF := by unfold backF back; fun_prop
@[fun_prop] lemma measurable_fwd : Measurable D.fwd := by unfold fwd; fun_prop
@[fun_prop] lemma measurable_read : Measurable (read : View × (J → Bool × (n → ℝ)) → _) := by unfold read; fun_prop
lemma measurableSet_passShort : MeasurableSet {q | D.passShort q} := by
  simp only [passShort, Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => ?_
  have h1 : MeasurableSet {q : ((View × (J → Bool)) × (J × n → ℝ)) × (J × n → ℝ) | q.1.1.2 j = true} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  have h2 : MeasurableSet {q : ((View × (J → Bool)) × (J × n → ℝ)) × (J × n → ℝ) | D.fwd q.2 j ∈ D.short} :=
    (by fun_prop : Measurable fun q : ((View × (J → Bool)) × (J × n → ℝ)) × (J × n → ℝ) => D.fwd q.2 j)
      D.measurableSet_short
  convert h1.compl.union h2 using 1
  ext q
  simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, imp_iff_not_or]

variable {D} (G : D.Good)
include G

lemma c_pos' (i : n) : 0 < D.c i := G.hc i ▸ add_pos (G.ha i) (G.hb i)
lemma bL_pos (l q) : 0 < D.bL l q := by unfold bL; split_ifs; exacts [G.hb _, c_pos' G _]
lemma aL_add (l q) : D.aL l q + D.bL l q = D.cL q := by unfold aL bL cL; split_ifs; exacts [G.hc _, zero_add _]

lemma icoef_nonneg (r j t v) : 0 ≤ D.short.indicator (D.coef r j t) v :=
  Set.indicator_nonneg (fun v hv => by
    unfold coef; split_ifs
    · exact mul_nonneg G.hp (Real.exp_pos _).le
    · exact sub_nonneg.mpr (G.test r j v hv)) v

lemma icoef_integrable (r j t) : Integrable (D.short.indicator (D.coef r j t)) (normal D.s) := by
  refine integrable_of_le_of_le ((D.measurable_coef r j t).indicator D.measurableSet_short).aestronglyMeasurable
    (ae_of_all _ (icoef_nonneg G r j t)) (ae_of_all _ fun v => ?_) (integrable_const 0) (integrable_const 1)
  refine Set.indicator_apply_le' (fun hv => ?_) fun _ => zero_le_one
  unfold coef; split_ifs
  · exact G.test r j v hv
  · exact sub_le_self _ (mul_nonneg G.hp (Real.exp_pos _).le)

lemma fail_nonneg (r j) : 0 ≤ D.fail r j := integral_nonneg (icoef_nonneg G r j false)
lemma W_nonneg (r) : 0 ≤ D.W r :=
  mul_nonneg measureReal_nonneg (Finset.prod_nonneg fun j _ => by split_ifs; exacts [G.hp, fail_nonneg G _ _])

lemma fwd_backF (ν : J → n → ℝ) : D.fwd (D.backF ν) = ν := by
  funext j i
  have h1 : (0 : ℝ) < D.a i := G.ha i
  have h2 : (0 : ℝ) < D.c i := c_pos' G i
  simp only [fwd, backF, back]; field_simp

lemma prior_map : D.prior.map D.backF = noise D.cL D.h := by
  have h1 := normal_flat (fun _ : J => D.s)
  have h2 := normal_map_back (a := fun q : J × n => D.a q.2) (c := D.cL) (s := Function.uncurry fun _ : J => D.s)
    (h := D.h) (fun q => G.ha _) (fun q => c_pos' G _) fun q => G.hs _
  rw [← h2, ← h1, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The product of `exp θ` over the passes. -/
def tilt (D : Data J n Run View) (r : Run × (J → Bool)) (ν : J → n → ℝ) : ℝ :=
  ∏ j, if r.2 j then Real.exp (logRatio D.a (D.x r.1 j) (ν j)) else 1

lemma lintegral_tilt (r : Run × (J → Bool)) (ν : J → n → ℝ) {Φ : (J × n → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ)
    (inv : ∀ z, Φ (mask r.2 z) = Φ z) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (ellN (D.yL r) (D.bL (D.tag r)) D.cL (z + D.backF ν))) * Φ z ∂normal D.cL =
      ENNReal.ofReal (D.tilt r ν) * ∫⁻ g, Φ (Function.uncurry (keep r.2 (D.x r.1 + ν + g)))
        ∂Measure.pi fun _ => normal D.b := by
  set m := Function.uncurry (keep r.2 (D.x r.1 + ν)) with hm
  have e : ∀ z, Real.exp (ellN (D.yL r) (D.bL (D.tag r)) D.cL (z + D.backF ν)) =
      D.tilt r ν * Real.exp (ellN m (D.bL (D.tag r)) D.cL z) := fun z => by
    simp only [ellN, Fintype.sum_prod_type]
    rw [Real.exp_sum, Real.exp_sum, tilt, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : r.2 j
    · simp only [hj, if_true, ← Real.exp_add, logRatio, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, yL, bL, tag,
        cL, hm, Function.uncurry, keep, backF, back, Pi.add_apply]
      congr 1
      exact Finset.sum_congr rfl fun i _ =>
        (logRatio_add_ell (G.ha i) (G.hb i) (by rw [← G.hc i]; rfl)).symm
    · have : ∀ i (t : ℝ), ell 0 (D.c i) (D.c i) t = 0 := fun i t => by
        have : (0 : ℝ) < D.c i := c_pos' G i
        simp [ell, this.ne']
      simp [hj, yL, bL, tag, cL, hm, Function.uncurry, keep, this]
  have t0 : 0 ≤ D.tilt r ν := Finset.prod_nonneg fun j _ => by split_ifs; exacts [(Real.exp_pos _).le, zero_le_one]
  simp_rw [e, ENNReal.ofReal_mul t0, mul_assoc]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_ellN (T := D.cL) _ (bL_pos G _) (fun q => c_pos' G _) hΦ,
    ← normal_map_add, lintegral_map hΦ (by fun_prop)]
  congr 1
  have e2 : D.bL (D.tag r) = Function.uncurry fun j => if r.2 j then D.b else D.c := by
    funext q; by_cases hq : r.2 q.1 <;> simp [bL, tag, Function.uncurry, hq]
  have m1 : Measurable fun g : J → n → ℝ => Φ (Function.uncurry (keep r.2 (D.x r.1 + ν + g))) := by fun_prop
  have e3 : ∀ g : J → n → ℝ, keep r.2 (D.x r.1 + ν + keep r.2 g) = keep r.2 (D.x r.1 + ν + g) := fun g => by
    funext j; simp only [keep, Pi.add_apply]; split_ifs <;> rfl
  have e4 := lintegral_pi_keep r.2 (fun _ => normal D.b) (fun j => normal (if r.2 j then D.b else D.c))
    (fun j hj => by rw [if_pos hj]) (fun j _ => measure_univ) m1
  simp only [e3, measure_univ, ite_self, Finset.prod_const_one, one_mul] at e4
  rw [e4, e2, ← normal_flat, lintegral_map (by fun_prop) (by fun_prop)]
  refine lintegral_congr fun g => ?_
  rw [← inv]
  congr 1
  funext q
  simp only [mask, hm, Function.uncurry, keep, Pi.add_apply]
  split_ifs <;> rfl

lemma lintegral_Q {φ : ((View × (J → Bool)) × (J × n → ℝ)) × (J × n → ℝ) → ℝ≥0∞} (hφ : Measurable φ)
    (inv : ∀ l z w, φ ((l, mask l.2 z), w) = φ ((l, z), w)) :
    ∫⁻ q, φ q ∂D.Q = ∑ r, ∫⁻ ν, ENNReal.ofReal (D.W r * D.tilt r ν) *
      ∫⁻ g, φ ((D.tag r, Function.uncurry (keep r.2 (D.x r.1 + ν + g))), D.backF ν)
        ∂(Measure.pi fun _ => normal D.b) ∂D.prior := by
  have dm := measurable_dens D.W D.tag D.yL D.bL D.cL
  have m2 : Measurable fun q => dens D.W D.tag D.yL D.bL D.cL (absorb q) * φ q := (dm.comp measurable_absorb).mul hφ
  rw [Q, pieceDist, smooth_dens_zero, lintegral_withDensity_eq_lintegral_mul _ (dm.comp measurable_absorb) hφ]
  change ∫⁻ q, dens D.W D.tag D.yL D.bL D.cL (absorb q) * φ q ∂_ = _
  rw [lintegral_prod_symm _ m2.aemeasurable, ← prior_map G, lintegral_map m2.lintegral_prod_left' (by fun_prop),
    noise_one, ← lintegral_finsetSum]
  · refine lintegral_congr fun ν => ?_
    refine (lintegral_mix (normal D.cL) D.tag (g := fun r z => ENNReal.ofReal (D.W r *
      Real.exp (ellN (D.yL r) (D.bL (D.tag r)) D.cL (z + D.backF ν)))) (fun r => by fun_prop)
      (φ := fun p => φ (p, D.backF ν)) (by fun_prop)).trans (Finset.sum_congr rfl fun r _ => ?_)
    simp_rw [ENNReal.ofReal_mul (W_nonneg G r), mul_assoc]
    rw [lintegral_const_mul _ (by fun_prop),
      lintegral_tilt G r ν (Φ := fun z => φ ((D.tag r, z), D.backF ν)) (by fun_prop) fun z => inv _ z _]
  · intro r _
    have : Measurable (D.tilt r) := Finset.measurable_prod _ fun j _ => by split_ifs <;> fun_prop
    exact Measurable.mul (by fun_prop) (Measurable.lintegral_prod_right' (f := fun q : (J → n → ℝ) × (J → n → ℝ) =>
      φ ((D.tag r, Function.uncurry (keep r.2 (D.x r.1 + q.1 + q.2))), D.backF q.1)) (by fun_prop))

omit G in
lemma lintegral_view [IsFiniteMeasure D.P] (ν : J → n → ℝ) {φ : (View × (J → Bool)) × (J × n → ℝ) → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ o, φ (read o) ∂viewDist D.P D.shown D.x D.a D.b D.p ν = ∑ r : Run × (J → Bool),
      (D.P {r.1} * ∏ j, ENNReal.ofReal (D.coef r.1 j (r.2 j) (ν j))) *
        ∫⁻ g, φ (D.tag r, Function.uncurry (keep r.2 (D.x r.1 + ν + g))) ∂Measure.pi fun _ => normal D.b := by
  have m0 : Measurable fun o : View × (J → Bool × (n → ℝ)) => φ (read o) := by fun_prop
  rw [viewDist, Measure.lintegral_bind Measurable.of_discrete.aemeasurable m0.aemeasurable, lintegral_fintype,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  set out : J → Bool → (n → ℝ) → Bool × (n → ℝ) := fun j t g => (t, if t then D.x r j + ν j + g else 0) with hout
  have om : ∀ j t, Measurable (out j t) := fun j t => by simp only [hout]; split_ifs <;> fun_prop
  have e : (fun j => attempt D.a D.b D.p (D.x r j) (ν j)) = fun j =>
      ENNReal.ofReal (D.coef r j true (ν j)) • (normal D.b).map (out j true) +
        ENNReal.ofReal (D.coef r j false (ν j)) • (normal D.b).map (out j false) := by
    funext j; simp [attempt, coef, hout]
  have fin : ∀ j t, IsFiniteMeasure (ENNReal.ofReal (D.coef r j t (ν j)) • (normal D.b).map (out j t)) :=
    fun j t => Measure.smul_finite _ ENNReal.ofReal_ne_top
  rw [lintegral_map m0 (by fun_prop), e,
    pi_add_eq_sum fun j t => ENNReal.ofReal (D.coef r j t (ν j)) • (normal D.b).map (out j t),
    lintegral_finsetSum_measure, Finset.sum_mul]
  refine Finset.sum_congr rfl fun Λ _ => ?_
  rw [pi_smul' _ (fun j => ENNReal.ofReal_ne_top), lintegral_smul_measure,
    ← Measure.pi_map_pi fun j => (om j (Λ j)).aemeasurable, lintegral_map (by fun_prop) (by fun_prop), smul_eq_mul,
    mul_comm (D.P {r}), mul_right_comm]
  rfl

/-- On short shifts the real experiment and the mixture agree. -/
lemma real_eq_mixture [IsFiniteMeasure D.P] {φ : ((View × (J → Bool)) × (J × n → ℝ)) × (J × n → ℝ) → ℝ≥0∞}
    (hφ : Measurable φ) (inv : ∀ l z w, φ ((l, mask l.2 z), w) = φ ((l, z), w))
    (inv' : ∀ l z w, φ ((l, z), mask l.2 w) = φ ((l, z), w)) :
    ∫⁻ ν in D.allShort, ∫⁻ o, φ (read o, D.backF ν) ∂viewDist D.P D.shown D.x D.a D.b D.p ν ∂D.prior =
      ∫⁻ q, {q | D.passShort q}.indicator φ q ∂D.Q := by
  rw [lintegral_Q G (hφ.indicator D.measurableSet_passShort) fun l z w => by
    by_cases hq : D.passShort ((l, z), w)
    · rw [Set.indicator_of_mem (show _ ∈ {q | D.passShort q} from hq),
        Set.indicator_of_mem (a := ((l, mask l.2 z), w)) (show _ ∈ {q | D.passShort q} from hq), inv]
    · rw [Set.indicator_of_notMem (show _ ∉ {q | D.passShort q} from hq),
        Set.indicator_of_notMem (a := ((l, mask l.2 z), w)) (show _ ∉ {q | D.passShort q} from hq)]]
  have e0 : ∀ ν, ∫⁻ o, φ (read o, D.backF ν) ∂viewDist D.P D.shown D.x D.a D.b D.p ν = _ :=
    fun ν => lintegral_view ν (φ := fun p => φ (p, D.backF ν)) (by fun_prop)
  simp_rw [e0]
  set Ψ : Run × (J → Bool) → (J → n → ℝ) → ℝ≥0∞ := fun r ν =>
    ∫⁻ g, φ ((D.tag r, Function.uncurry (keep r.2 (D.x r.1 + ν + g))), D.backF ν) ∂Measure.pi fun _ => normal D.b
    with hΨ
  have Ψm : ∀ r, Measurable (Ψ r) := fun r => Measurable.lintegral_prod_right'
    (f := fun q : (J → n → ℝ) × (J → n → ℝ) =>
      φ ((D.tag r, Function.uncurry (keep r.2 (D.x r.1 + q.1 + q.2))), D.backF q.1)) (by fun_prop)
  have Ψk : ∀ r ν, Ψ r (keep r.2 ν) = Ψ r ν := fun r ν => by
    refine lintegral_congr fun g => ?_
    have e1 : keep r.2 (D.x r.1 + keep r.2 ν + g) = keep r.2 (D.x r.1 + ν + g) := by
      funext j; simp only [keep, Pi.add_apply]; split_ifs <;> rfl
    have e2 : D.backF (keep r.2 ν) = mask (D.tag r).2 (D.backF ν) := by
      funext q; by_cases hq : r.2 q.1 <;> simp [backF, back, keep, mask, tag, hq]
    rw [e1, e2, inv']
  change ∫⁻ ν in D.allShort, ∑ r : Run × (J → Bool),
    (D.P {r.1} * ∏ j, ENNReal.ofReal (D.coef r.1 j (r.2 j) (ν j))) * Ψ r ν ∂D.prior = _
  rw [lintegral_finsetSum _ fun r _ => by have := Ψm r; fun_prop]
  refine Finset.sum_congr rfl fun r _ => ?_
  set ic : J → (n → ℝ) → ℝ := fun j => D.short.indicator (D.coef r.1 j (r.2 j)) with hic
  set ic' : J → (n → ℝ) → ℝ := fun j v => if r.2 j then ic j v else 1 with hic'
  have n1 : ∀ j v, 0 ≤ ic j v := fun j => icoef_nonneg G _ j _
  have n2 : ∀ j v, 0 ≤ ic' j v := fun j v => by simp only [hic']; split_ifs; exacts [n1 j v, zero_le_one]
  have i1 : ∀ j, Integrable (ic j) (normal D.s) := fun j => icoef_integrable G _ j _
  have i2 : ∀ j, Integrable (ic' j) (normal D.s) := fun j => by
    simp only [hic']; split_ifs; exacts [i1 j, integrable_const _]
  have m1 : ∀ j, Measurable (ic j) := fun j => (D.measurable_coef _ j _).indicator D.measurableSet_short
  have m2 : ∀ j, Measurable (ic' j) := fun j => by simp only [hic']; split_ifs; exacts [m1 j, measurable_const]
  have f1 : ∀ j, IsFiniteMeasure ((normal D.s).withDensity fun v => ENNReal.ofReal (ic j v)) :=
    fun j => isFiniteMeasure_withDensity_ofReal (i1 j).2
  have f2 : ∀ j, IsFiniteMeasure ((normal D.s).withDensity fun v => ENNReal.ofReal (ic' j v)) :=
    fun j => isFiniteMeasure_withDensity_ofReal (i2 j).2
  have key := lintegral_pi_keep r.2 (fun j => (normal D.s).withDensity fun v => ENNReal.ofReal (ic j v))
    (fun j => (normal D.s).withDensity fun v => ENNReal.ofReal (ic' j v)) (fun j hj => by simp [hic', hj])
    (fun j hj => by simp [hic', hj]) (Ψm r)
  rw [pi_withDensity _ n1 i1, pi_withDensity _ n2 i2] at key
  simp only [Ψk] at key
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (Ψm r),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (Ψm r), ← lintegral_const_mul _ (by fun_prop)] at key
  calc _ = D.P {r.1} * ∫⁻ ν, ENNReal.ofReal (∏ j, ic j (ν j)) * Ψ r ν ∂D.prior := by
        rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_indicator D.measurableSet_allShort]
        refine lintegral_congr fun ν => ?_
        by_cases hν : ν ∈ D.allShort
        · rw [Set.indicator_of_mem hν, ENNReal.ofReal_prod_of_nonneg fun j _ => n1 j _, mul_assoc]
          congr 2
          exact Finset.prod_congr rfl fun j _ => by rw [hic]; simp only [Set.indicator_of_mem (hν j trivial)]
        · rw [Set.indicator_of_notMem hν]
          simp only [allShort, Set.mem_pi, Set.mem_univ, forall_const, not_forall] at hν
          obtain ⟨j, hj⟩ := hν
          rw [Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)]
          simp
    _ = _ := by
        erw [key]
        rw [← lintegral_const_mul _ (by fun_prop)]
        refine lintegral_congr fun ν => ?_
        have e1 : (∏ j, if r.2 j then 1 else ((normal D.s).withDensity fun v => ENNReal.ofReal (ic j v)) Set.univ) =
            ENNReal.ofReal (∏ j, if r.2 j then 1 else D.fail r.1 j) := by
          rw [ENNReal.ofReal_prod_of_nonneg fun j _ => by split_ifs; exacts [zero_le_one, fail_nonneg G _ _]]
          refine Finset.prod_congr rfl fun j _ => ?_
          split_ifs with hj
          · simp
          · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
              ← ofReal_integral_eq_lintegral_ofReal (i1 j) (ae_of_all _ (n1 j))]
            simp [hic, hj, fail]
        rw [e1, Pi.mul_apply]
        by_cases hν : ∀ j, r.2 j → ν j ∈ D.short
        · have e2 : ∀ z, D.passShort ((D.tag r, z), D.backF ν) := fun z => by
            simpa only [passShort, fwd_backF G, tag] using hν
          simp only [Set.indicator, Set.mem_ofPred_eq, e2, if_true]
          rw [← mul_assoc, ← mul_assoc, ← ofReal_measureReal (μ := D.P), ← ENNReal.ofReal_mul measureReal_nonneg,
            ← ENNReal.ofReal_mul (mul_nonneg measureReal_nonneg (Finset.prod_nonneg fun j _ => by
              split_ifs; exacts [zero_le_one, fail_nonneg G _ _]))]
          congr 2
          simp only [W, tilt, mul_assoc, ← Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl fun j _ => ?_
          by_cases hj : r.2 j
          · simp [hic', hic, hj, Set.indicator_of_mem (hν j hj), coef]
          · simp [hic', hj]
        · have e2 : ∀ z, ¬ D.passShort ((D.tag r, z), D.backF ν) := fun z => by
            simpa only [passShort, fwd_backF G, tag] using hν
          simp only [Set.indicator, Set.mem_ofPred_eq, e2, if_false, lintegral_zero, mul_zero]
          simp only [not_forall] at hν
          obtain ⟨j, hj, hν⟩ := hν
          rw [Finset.prod_eq_zero (f := fun j => ic' j (ν j)) (Finset.mem_univ j)
            (by simp [hic', hic, hj, Set.indicator_of_notMem hν])]
          simp

end Data

end LowerBounds.Squares

end
