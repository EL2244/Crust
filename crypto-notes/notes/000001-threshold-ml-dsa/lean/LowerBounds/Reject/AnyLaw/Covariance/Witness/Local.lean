import LowerBounds.Reject.AnyLaw.Covariance.Witness.Always
/-! # Local tests are key-free under free inputs, party by party -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Covariance
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (hell lintegral_pi_prod)
open scoped ENNReal NNReal

variable {T : ℕ} {D U G : Type} [MeasurableSpace D] [MeasurableSpace U] [MeasurableSpace G] [AddCommGroup G]

/-- Each party keeps its state with chance `k j d s`, and the attempt passes if all do. -/
def localTest (P : Parties T D U G) (k : Fin T → D → U × G → ℝ≥0) : Test T D U G where
  toParties := P
  acc d x := ∏ j, k j d (x j)

variable {P : Parties T D U G} {k : Fin T → D → U × G → ℝ≥0}

theorem ok_localTest (hP : P.Ok) (hm : ∀ j, Measurable (uncurry (k j))) (h1 : ∀ j d s, k j d s ≤ 1) : (localTest P k).Ok :=
  ⟨hP, Finset.measurable_prod (f := fun j (p : D × (Fin T → U × G)) => k j p.1 (p.2 j)) univ fun j _ =>
    (hm j).comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)),
    fun d _ => prod_le_one' fun j _ => h1 j d _⟩

theorem pass_at_localTest (hP : P.Ok) (hk : ∀ d z, P.keep d z = 1) (hm : ∀ j, Measurable (uncurry (k j)))
    {B : Fin T → D → Set (U × G)} (hB : ∀ i, (localTest P k).Allowed i (B i)) (d : D) :
    ∫⁻ x, (localTest P k).both d x ∂(localTest P k).playDist B d = ∏ j, ∫⁻ s, k j d s ∂(P.stateDist j d)[|B j d] := by
  have := fun i => prob_state hP i d
  have : ∀ i, IsProbabilityMeasure (P.stateDist i d)[|B i d] := fun i => cond_isProbabilityMeasure ((hB i).2 d)
  rw [← lintegral_pi_prod _ fun j => ((hm j).of_uncurry_left (x := d)).coe_nnreal_ennreal]
  exact lintegral_congr fun x => by simp [Test.both, localTest, hk]

/-- If each party keeps with chance at least `a`, the test passes with chance at least `a ^ T`. -/
theorem le_pass_localTest (hP : P.Ok) (hk : ∀ d z, P.keep d z = 1) (hm : ∀ j, Measurable (uncurry (k j))) {a : ℝ≥0∞}
    (ha : ∀ j d, a ≤ ∫⁻ s, k j d s ∂P.stateDist j d) : a ^ T ≤ (localTest P k).passHonest := by
  have : IsProbabilityMeasure (localTest P k).data := hP.2.1
  refine le_trans (by simp) (lintegral_mono (f := fun _ => a ^ T) fun d => ?_)
  rw [pass_at_localTest hP hk hm (allowed_univ (M := localTest P k) hP)]
  have := fun i => prob_state hP i d
  simpa using prod_le_prod' (s := univ) fun j _ => ha j d

/-- If what each party shows on a keep lies near a function `g` that reads no key part, the test is key-free. -/
theorem keyFree_localTest (hP : P.Ok) (hk : ∀ d z, P.keep d z = 1) (hm : ∀ j, Measurable (uncurry (k j)))
    {g : Fin T → D → G → ℝ≥0} (hg : ∀ j, Measurable (uncurry (g j))) {ε : ℝ}
    (h : ∀ j d, ∫⁻ u, ∫⁻ z, ENNReal.ofReal (hell (P.density j d (fun s => k j d s) u z) (g j d z)) ∂P.vol ∂P.key j ≤
      ENNReal.ofReal ε * ∫⁻ s, k j d s ∂P.stateDist j d) : (localTest P k).KeyFree ε := by
  intro j B hB hj
  let c : D → (Fin T → U × G) → ℝ≥0 := fun d x => ∏ i ∈ univ.erase j, k i d (x i)
  have cm : Measurable (uncurry c) :=
    Finset.measurable_prod (f := fun i (p : D × (Fin T → U × G)) => k i p.1 (p.2 i)) _ fun i _ =>
      (hm i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  refine ⟨fun p => c p.1 p.2.1 * g j p.1 p.2.2, (cm.comp (measurable_fst.prodMk measurable_snd.fst)).mul
    ((hg j).comp (measurable_fst.prodMk measurable_snd.snd)), le_trans ?_ (mul_le_mul_right (le_max_right _ _) _)⟩
  rw [Test.pass, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun d => ?_
  have := fun i => prob_state hP i d
  have : ∀ i, IsProbabilityMeasure (P.stateDist i d)[|B i d] := fun i => cond_isProbabilityMeasure ((hB i).2 d)
  have e : ∀ x, ∫⁻ u, ∫⁻ z, ENNReal.ofReal (hell ((localTest P k).density j d
      (fun s => (localTest P k).both d (update x j s)) u z) ((c d x * g j d z : ℝ≥0) : ℝ)) ∂P.vol ∂P.key j =
      c d x * ∫⁻ u, ∫⁻ z, ENNReal.ofReal (hell (P.density j d (fun s => k j d s) u z) (g j d z)) ∂P.vol ∂P.key j := fun x => by
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_congr fun u => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_congr fun z => ?_
    have hb : ∀ s, (localTest P k).both d (update x j s) = c d x * k j d s := fun s => by
      simp only [Test.both, localTest, hk, mul_one, c]
      rw [← prod_erase_mul _ _ (mem_univ j), update_self]
      exact congrArg (· * _) (prod_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)])
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (c d x).coe_nonneg, ← Gauss.hell_mul (c d x).coe_nonneg]
    simp only [Parties.density, hb, NNReal.coe_mul]
    rw [mul_left_comm]; rfl
  have e2 : ∫⁻ x, c d x ∂(localTest P k).playDist B d = ∏ i ∈ univ.erase j, ∫⁻ s, k i d s ∂(P.stateDist i d)[|B i d] := by
    have h2 := lintegral_pi_prod (fun i => (P.stateDist i d)[|B i d]) (f := fun i s => if i = j then 1 else k i d s)
      fun i => by
        split_ifs
        exacts [measurable_const, ((hm i).of_uncurry_left (x := d)).coe_nnreal_ennreal]
    simp only [← prod_erase_mul _ _ (mem_univ j), if_true, mul_one, lintegral_const, measure_univ] at h2
    refine (lintegral_congr fun x => ?_).trans (h2.trans (prod_congr rfl fun i hi => ?_))
    · rw [ENNReal.ofNNReal_finsetProd]; exact prod_congr rfl fun i hi => (if_neg (ne_of_mem_erase hi)).symm
    · simp only [if_neg (ne_of_mem_erase hi)]
  refine (lintegral_congr e).trans_le ?_
  rw [lintegral_mul_const _ (cm.of_uncurry_left (x := d)).coe_nnreal_ennreal, e2, pass_at_localTest hP hk hm hB,
    ← prod_erase_mul _ _ (mem_univ j), mul_left_comm, hj, cond_univ]
  exact mul_le_mul_right (h j d) _

end LowerBounds.Reject.AnyLaw.Covariance
