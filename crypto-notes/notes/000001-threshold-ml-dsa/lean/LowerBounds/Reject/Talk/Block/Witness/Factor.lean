import LowerBounds.Reject.Talk.Block.Witness.Basic
/-! # Blocks in which each party's chance is a key-free factor times a cut

If the chance of each passing transcript, given party `j`'s released state, is a factor that does not read this state
times the chance with which the local cut keeps it, then the block has a key-free proof at the error of one cut. -/
noncomputable section
namespace LowerBounds.Reject.Talk.Block
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State hell cut_bounds)
open scoped ENNReal NNReal

variable {T R n J : ℕ} {D Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω]

/-- The chance with which the cut at level `g` keeps a state under challenge `k`. -/
def cut (S : Setting T R n J D Ω) (g : ℝ) (j : Fin T) (d : D) (k : Fin J) (s : State R n) : ℝ :=
  min 1 (g * S.gauss.ratio j (S.chal d k) s)

theorem measurable_cut {S : Setting T R n J D Ω} (hS : S.Ok) (g : ℝ) (j : Fin T) (k : Fin J) :
    Measurable fun p : D × State R n => cut S g j p.1 k p.2 := by
  have hm : Measurable fun p : D × State R n => S.gauss.mul (S.chal p.1 k) p.2.1 :=
    Measurable.of_eval fun rk => Finset.measurable_sum _ fun b _ =>
      ((hS.2.2 k rk.2 b).comp measurable_fst).mul ((measurable_pi_apply _).comp measurable_snd.fst)
  have hp := S.gauss.measurable_pieceDensity j
  exact measurable_const.min (((hp.comp (measurable_snd.snd.add hm)).div (hp.comp measurable_snd.snd)).const_mul g)

theorem measurable_cut_at (S : Setting T R n J D Ω) (g : ℝ) (j : Fin T) (d : D) (k : Fin J) : Measurable (cut S g j d k) :=
  measurable_const.min ((S.gauss.measurable_ratio j (S.chal d k)).const_mul g)

theorem cut_nonneg (S : Setting T R n J D Ω) {g : ℝ} (hg : 0 ≤ g) (j : Fin T) (d : D) (k : Fin J) (s : State R n) :
    0 ≤ cut S g j d k s := le_min zero_le_one (mul_nonneg hg (S.gauss.ratio_nonneg j _ s))

/-- The error of the cut's simulation, given the key part. -/
def cutError (S : Setting T R n J D Ω) (g : ℝ) (j : Fin T) (d : D) (k : Fin J) (u : Vec R n) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (hell (S.gauss.pieceDensity j (z - S.gauss.mul (S.chal d k) u) *
    cut S g j d k (u, z - S.gauss.mul (S.chal d k) u)) (1 * g * S.gauss.pieceDensity j z))

theorem measurable_cutError (S : Setting T R n J D Ω) (g : ℝ) (j : Fin T) (d : D) (k : Fin J) :
    Measurable (cutError S g j d k) := by
  have hφ := S.gauss.measurable_pieceDensity j
  have hk : Measurable (cut S g j d k) := measurable_cut_at S g j d k
  have hb : Measurable fun p : Vec R n × Vec R n => (p.1, p.2 - S.gauss.mul (S.chal d k) p.1) :=
    measurable_fst.prodMk (measurable_snd.sub ((S.gauss.measurable_mul _).comp measurable_fst))
  have h1 : Measurable fun p : Vec R n × Vec R n => S.gauss.pieceDensity j (p.2 - S.gauss.mul (S.chal d k) p.1) *
      cut S g j d k (p.1, p.2 - S.gauss.mul (S.chal d k) p.1) := (hφ.comp hb.snd).mul (hk.comp hb)
  have h2 : Measurable fun p : Vec R n × Vec R n => 1 * g * S.gauss.pieceDensity j p.2 :=
    (hφ.comp measurable_snd).const_mul _
  have h3 := (Gauss.measurable_hell h1 h2).lintegral_prod_right' (ν := volume)
  exact h3

theorem cut_mean {S : Setting T R n J D Ω} (h : S.gauss.PiecesOk) {g μ ε : ℝ} {s : ℕ} (hg : 0 ≤ g) (hs : 0 < s)
    (hε : 0 ≤ ε) (hμ0 : 0 ≤ μ) (j : Fin T) (d : D) (k : Fin J)
    (hμ : ∫⁻ x, ENNReal.ofReal (S.gauss.ratio j (S.chal d k) x ^ (s + 1)) ∂S.gauss.stateDist j ≤ ENNReal.ofReal μ)
    (he : g ^ (s + 1) * μ / (exp 1 * s) ^ 2 ≤ ε * (g - g ^ (s + 1) * μ)) :
    ENNReal.ofReal (g - g ^ (s + 1) * μ) ≤ ∫⁻ a, ENNReal.ofReal (cut S g j d k a) ∂S.gauss.stateDist j ∧
    ∫⁻ u, cutError S g j d k u ∂S.gauss.keyDist j ≤
      ENNReal.ofReal ε * ∫⁻ a, ENNReal.ofReal (cut S g j d k a) ∂S.gauss.stateDist j := by
  have cb := cut_bounds (S.gauss.stateDist j) (S.gauss.measurable_ratio j (S.chal d k))
    (S.gauss.ratio_nonneg j _) hg hs hμ0 (S.gauss.ratio_mean j _ h) hμ
  have hE : ∫⁻ u, cutError S g j d k u ∂S.gauss.keyDist j = ENNReal.ofReal 1 * ∫⁻ a, ENNReal.ofReal
      (hell (cut S g j d k a) (g * S.gauss.ratio j (S.chal d k) a)) ∂S.gauss.stateDist j := by
    refine Eq.trans (lintegral_congr fun u => ?_) (Gauss.Model.error_at
      (M := {S.gauss with acc := fun _ y => 1 * cut S g j d k (y j)}) h j (S.chal d k) (fun _ => 0) zero_le_one (g := g)
      fun a => by simp only [update_self]; rfl)
    simp only [Gauss.Model.passDensity, update_self, one_mul, cutError]
    rfl
  refine ⟨cb.1, ?_⟩
  rw [hE, ENNReal.ofReal_one, one_mul]
  refine cb.2.trans ((ENNReal.ofReal_le_ofReal he).trans ?_)
  rw [ENNReal.ofReal_mul hε]; exact mul_le_mul_right cb.1 _

variable {P : Plain T R n J D ((Fin J → Vec R n) × Ω) Msg}

/-- The chance of a passing transcript is the mean of `chance` over the others' holdings and `j`'s released state. -/
theorem play_passes [Countable Msg] (hP : P.Ok) (hp : Pieces P) (j : Fin T) (d : D) (tr : List Msg) (k : Fin J) :
    P.play {x | P.Passes d x tr k} =
      ∫⁻ x, ∫⁻ s, chance (fun _ l => l) P j d x tr k s ∂P.gauss.stateDist j ∂P.play := by
  have := hP.1.2.1
  have hm : MeasurableSet {x | P.Passes d x tr k} := measurable_prodMk_left (Plain.measurableSet_passes hP tr k)
  have hi : Measurable fun x => ({x | P.Passes d x tr k}.indicator 1 x : ℝ≥0∞) := measurable_one.indicator hm
  have e := Gauss.lintegral_update (fun i => (P.gauss.stateDist i).prod (P.coins i)) j
    ((P.gauss.stateDist j).prod (P.coins j)) hi
  rw [update_eq_self, lintegral_indicator_one hm] at e
  refine e.trans ((lintegral_lintegral_swap (f := fun x a => ({x | P.Passes d x tr k}.indicator 1 (update x j a) : ℝ≥0∞))
    (hi.comp measurable_update').aemeasurable).symm.trans (lintegral_congr fun x => ?_))
  have hx : MeasurableSet {a | P.Passes d (update x j a) tr k} := measurable_update x hm
  exact (lintegral_indicator_one hx).trans (((preserving_swap hp k j).measure_preimage hx.nullMeasurableSet).symm.trans
    (Measure.prod_apply (measurable_swap k hx)))

theorem play_pass [Countable Msg] (hP : P.Ok) (d : D) :
    P.play {x | ∃ tr k, P.Passes d x tr k} = ∑' tr, ∑ k, P.play {x | P.Passes d x tr k} := by
  have e : {x | ∃ tr k, P.Passes d x tr k} = ⋃ p : List Msg × Fin J, {x | P.Passes d x p.1 p.2} := by ext x; simp
  have hm : ∀ p : List Msg × Fin J, MeasurableSet {x | P.Passes d x p.1 p.2} := fun p =>
    measurable_prodMk_left (Plain.measurableSet_passes hP p.1 p.2)
  have hd : Pairwise (Disjoint on fun p : List Msg × Fin J => {x | P.Passes d x p.1 p.2}) := fun p p' h =>
    Set.disjoint_left.2 fun x h1 h2 => h (Prod.ext (Plain.Passes.unique h1 h2).1 (Plain.Passes.unique h1 h2).2)
  rw [e, measure_iUnion hd hm, ENNReal.tsum_prod']
  simp only [tsum_fintype]

theorem keyFree_of_factor [Countable Msg] (hP : P.Ok) (hp : Pieces P) (h : P.gauss.PiecesOk) {g μ ε : ℝ} {s : ℕ}
    (hg : 0 ≤ g) (hs : 0 < s) (hε : 0 ≤ ε) (hμ0 : 0 ≤ μ)
    (hμ : ∀ j d k, ∫⁻ x, ENNReal.ofReal (P.gauss.ratio j (P.chal d k) x ^ (s + 1)) ∂P.gauss.stateDist j ≤ ENNReal.ofReal μ)
    (he : g ^ (s + 1) * μ / (exp 1 * s) ^ 2 ≤ ε * (g - g ^ (s + 1) * μ))
    (c : Fin T → List Msg → Fin J → D × (Fin T → Hold R n ((Fin J → Vec R n) × Ω)) → ℝ)
    (hc : ∀ j tr k, Measurable (c j tr k)) (hc0 : ∀ j tr k p, 0 ≤ c j tr k p)
    (hch : ∀ j d x tr k a, chance (fun _ l => l) P j d x tr k a =
      ENNReal.ofReal (c j tr k (d, x) * cut P.toSetting g j d k a)) : KeyFree (fun _ l => l) P ε := fun j => by
  have hφ := P.gauss.measurable_pieceDensity j
  refine ⟨fun tr k p => c j tr k (p.1, p.2.1) * (1 * g * P.gauss.pieceDensity j p.2.2), fun tr k =>
    ((hc j tr k).comp (measurable_fst.prodMk measurable_snd.fst)).mul ((hφ.comp measurable_snd.snd).const_mul _), ?_⟩
  rw [Plain.pass, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun d => ?_
  have hk : ∀ k, Measurable (cut P.toSetting g j d k) := measurable_cut_at _ g j d
  let E : Fin J → Vec R n → ℝ≥0∞ := cutError P.toSetting g j d
  let K : Fin J → ℝ≥0∞ := fun k => ∫⁻ a, ENNReal.ofReal (cut P.toSetting g j d k a) ∂P.gauss.stateDist j
  have hEm : ∀ k, Measurable (E k) := measurable_cutError _ g j d
  have hE : ∀ k, ∫⁻ u, E k u ∂P.gauss.keyDist j ≤ ENNReal.ofReal ε * K k := fun k =>
    (cut_mean h hg hs hε hμ0 j d k (hμ j d k) he).2
  have hcx : ∀ tr k, Measurable fun x => ENNReal.ofReal (c j tr k (d, x)) := fun tr k =>
    ((hc j tr k).comp measurable_prodMk_left).ennreal_ofReal
  have e1 : ∀ x u tr k, ∫⁻ z, ENNReal.ofReal (hell (P.density j (P.chal d k) (chance (fun _ l => l) P j d x tr k) u z)
      (c j tr k (d, x) * (1 * g * P.gauss.pieceDensity j z))) = ENNReal.ofReal (c j tr k (d, x)) * E k u :=
    fun x u tr k => by
      refine Eq.trans (lintegral_congr fun z => ?_) (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
      rw [← ENNReal.ofReal_mul (hc0 _ _ _ _), ← Gauss.hell_mul (hc0 _ _ _ _), Setting.density, hch,
        ENNReal.toReal_ofReal (mul_nonneg (hc0 _ _ _ _) (cut_nonneg _ hg _ _ _ _)), mul_left_comm]
  have e2 : ∀ tr k, P.play {x | P.Passes d x tr k} = ∫⁻ x, ENNReal.ofReal (c j tr k (d, x)) * K k ∂P.play :=
    fun tr k => by
      rw [play_passes hP hp j]
      refine lintegral_congr fun x => ?_
      simp only [hch, ENNReal.ofReal_mul (hc0 _ _ _ _)]
      exact lintegral_const_mul _ (hk k).ennreal_ofReal
  simp only [e1]
  rw [play_pass hP]
  simp only [e2]
  simp_rw [← lintegral_finsetSum _ fun k _ => (hcx _ k).mul_const (K k)]
  rw [← lintegral_tsum fun tr => (Finset.measurable_sum _ fun k _ => (hcx tr k).mul_const (K k)).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [lintegral_tsum fun tr => (Finset.measurable_sum _ fun k _ => (hEm k).const_mul _).aemeasurable,
    ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun tr => ?_
  rw [lintegral_finsetSum _ fun k _ => (hEm k).const_mul _, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [lintegral_const_mul _ (hEm k), mul_left_comm]
  exact mul_le_mul_right (hE k) _

end LowerBounds.Reject.Talk.Block
