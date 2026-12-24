import LowerBounds.Reject.Talk.Witness.Turns
/-! # The local cut as a plain protocol

Each party keeps its state with chance `min 1 (g · ratio)` and says so in its turn. The one passing transcript and the
response of the party outside the coalition have a key-free simulation. -/
noncomputable section
namespace LowerBounds.Reject.Talk
open MeasureTheory ProbabilityTheory Real Function Set
open LowerBounds.Reject.Gauss (Vec State hell lintegral_pi_prod cut_bounds)
open scoped ENNReal NNReal

variable {T R n : ℕ} {D : Type} [MeasurableSpace D]

/-- The chance with which the cut at level `g` keeps a state. -/
def cutKeep (S : Setting T R n 1 D ℝ) (g : ℝ) (j : Fin T) (d : D) (s : State R n) : ℝ :=
  min 1 (g * S.gauss.ratio j (S.chal d 0) s)

/-- The states and coins with which party `j` keeps. -/
def keeps (keep : Fin T → D → State R n → ℝ) (j : Fin T) (d : D) : Set (Hold R n ℝ) := {p | p.2 ≤ keep j d p.1}

variable {S : Setting T R n 1 D ℝ} {keep : Fin T → D → State R n → ℝ}

theorem measurable_cutKeep (hS : S.Ok) (g : ℝ) (j : Fin T) :
    Measurable fun p : D × State R n => cutKeep S g j p.1 p.2 := by
  have hm : Measurable fun p : D × State R n => S.gauss.mul (S.chal p.1 0) p.2.1 :=
    Measurable.of_eval fun rk => Finset.measurable_sum _ fun k _ =>
      ((hS.2.2 0 rk.2 k).comp measurable_fst).mul ((measurable_pi_apply _).comp measurable_snd.fst)
  have hp := S.gauss.measurable_pieceDensity j
  exact measurable_const.min (((hp.comp (measurable_snd.snd.add hm)).div (hp.comp measurable_snd.snd)).const_mul g)

theorem measurableSet_keeps (hk : ∀ j, Measurable fun p : D × State R n => keep j p.1 p.2) (j : Fin T) :
    MeasurableSet {p : D × Hold R n ℝ | p.2 ∈ keeps keep j p.1} :=
  measurableSet_le measurable_snd.snd ((hk j).comp (measurable_fst.prodMk measurable_snd.fst))

theorem measure_keeps (hk : ∀ j, Measurable fun p : D × State R n => keep j p.1 p.2) (h1 : ∀ j d s, keep j d s ≤ 1)
    (j : Fin T) (d : D) :
    (S.gauss.stateDist j).prod uniform (keeps keep j d) = ∫⁻ s, ENNReal.ofReal (keep j d s) ∂S.gauss.stateDist j := by
  have hm : MeasurableSet (keeps keep j d) := measurable_prodMk_left (measurableSet_keeps hk j)
  rw [Measure.prod_apply hm]
  exact lintegral_congr fun s => uniform_le (h1 j d s)

theorem pass_at_turns (hu : S.coins = fun _ => uniform) (hk : ∀ j, Measurable fun p : D × State R n => keep j p.1 p.2)
    (h1 : ∀ j d s, keep j d s ≤ 1) (d : D) : S.play {x | ∃ tr k, (turns S keep).Passes d x tr k} =
      ∏ j, ∫⁻ s, ENNReal.ofReal (keep j d s) ∂S.gauss.stateDist j := by
  have e : {x | ∃ tr k, (turns S keep).Passes d x tr k} = univ.pi fun j => keeps keep j d := by
    ext x; simp [passes_turns, keeps]
  rw [e, Setting.play, hu, Measure.pi_pi]
  exact Finset.prod_congr rfl fun j _ => measure_keeps hk h1 j d

open Classical in
/-- One if all parties but `j` keep, and else zero. -/
def others (keep : Fin T → D → State R n → ℝ) (j : Fin T) (d : D) (x : Fin T → Hold R n ℝ) : ℝ :=
  if ∀ i, i ≠ j → x i ∈ keeps keep i d then 1 else 0

omit [MeasurableSpace D] in
theorem others_nonneg (j : Fin T) (d : D) (x : Fin T → Hold R n ℝ) : 0 ≤ others keep j d x := by
  unfold others; split_ifs <;> norm_num

theorem measurable_others (hk : ∀ j, Measurable fun p : D × State R n => keep j p.1 p.2) (j : Fin T) :
    Measurable fun p : D × (Fin T → Hold R n ℝ) => others keep j p.1 p.2 := by
  refine Measurable.ite ?_ measurable_const measurable_const
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
  have hm : Measurable fun p : D × (Fin T → Hold R n ℝ) => (p.1, p.2 i) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  exact hm (measurableSet_keeps hk i)

theorem mean_others (hu : S.coins = fun _ => uniform) (hk : ∀ j, Measurable fun p : D × State R n => keep j p.1 p.2)
    (h1 : ∀ j d s, keep j d s ≤ 1) (j : Fin T) (d : D) : ∫⁻ x, ENNReal.ofReal (others keep j d x) ∂S.play =
      ∏ i ∈ Finset.univ.erase j, ∫⁻ s, ENNReal.ofReal (keep i d s) ∂S.gauss.stateDist i := by
  have hm : ∀ i, MeasurableSet (keeps keep i d) := fun i => measurable_prodMk_left (measurableSet_keeps hk i)
  have e : (fun x => ENNReal.ofReal (others keep j d x)) =
      (univ.pi fun i => if i = j then univ else keeps keep i d).indicator 1 := by
    funext x
    have : x ∈ (univ.pi fun i => if i = j then univ else keeps keep i d) ↔ ∀ i, i ≠ j → x i ∈ keeps keep i d := by
      simp only [mem_pi, mem_univ, true_imp_iff]
      exact forall_congr' fun i => by by_cases hi : i = j <;> simp [hi]
    by_cases hx : ∀ i, i ≠ j → x i ∈ keeps keep i d
    · rw [indicator_of_mem (this.2 hx), others, if_pos hx]; simp
    · rw [indicator_of_notMem (mt this.1 hx), others, if_neg hx]; simp
  rw [e, lintegral_indicator_one (MeasurableSet.univ_pi fun i => by split_ifs; exacts [.univ, hm i]), Setting.play, hu,
    Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), if_pos rfl, measure_univ, one_mul]
  exact Finset.prod_congr rfl fun i hi => by rw [if_neg (Finset.ne_of_mem_erase hi), measure_keeps hk h1]

theorem chance_turns (hu : S.coins = fun _ => uniform) (h0 : ∀ j d s, 0 ≤ keep j d s) (h1 : ∀ j d s, keep j d s ≤ 1)
    (j : Fin T) (d : D) (x : Fin T → Hold R n ℝ) (tr : List Bool) (k : Fin 1) (s : State R n) :
    ((turns S keep).chance j d x tr k s).toReal =
      if tr = List.replicate T true then others keep j d x * keep j d s else 0 := by
  have e : ∀ ω, (∀ i, (update x j (s, ω) i).2 ≤ keep i d (update x j (s, ω) i).1) ↔
      (∀ i, i ≠ j → x i ∈ keeps keep i d) ∧ ω ≤ keep j d s := fun ω =>
    ⟨fun h => ⟨fun i hi => by have := h i; rwa [update_of_ne hi] at this, by simpa only [update_self] using h j⟩,
      fun h i => by
        by_cases hi : i = j
        · subst hi; simpa only [update_self] using h.2
        · rw [update_of_ne hi]; exact h.1 i hi⟩
  change (S.coins j _).toReal = _
  simp only [passes_turns, e, hu, others]
  split_ifs with ht hx
  · simp only [ht, true_and, iff_true_intro hx, one_mul]
    rw [uniform_le (h1 j d s), ENNReal.toReal_ofReal (h0 j d s)]
  · simp [hx]
  · simp [ht]

/-- **The local cut, spoken in turn**, is a plain protocol with a key-free proof, and it passes often. -/
theorem cut_turns (hS : S.Ok) (hu : S.coins = fun _ => uniform) (h : S.gauss.PiecesOk) {g μ ε : ℝ} {s : ℕ} (hg : 0 ≤ g)
    (hs : 0 < s) (hε : 0 ≤ ε) (hμ0 : 0 ≤ μ)
    (hμ : ∀ j d, ∫⁻ x, ENNReal.ofReal (S.gauss.ratio j (S.chal d 0) x ^ (s + 1)) ∂S.gauss.stateDist j ≤ ENNReal.ofReal μ)
    (he : g ^ (s + 1) * μ / (exp 1 * s) ^ 2 ≤ ε * (g - g ^ (s + 1) * μ)) :
    (turns S (cutKeep S g)).Ok ∧ (turns S (cutKeep S g)).KeyFree ε ∧
      ENNReal.ofReal (g - g ^ (s + 1) * μ) ^ T ≤ (turns S (cutKeep S g)).pass := by
  have hk := measurable_cutKeep hS g
  have h0 : ∀ j d a, 0 ≤ cutKeep S g j d a := fun j d a =>
    le_min zero_le_one (mul_nonneg hg (S.gauss.ratio_nonneg j _ a))
  have h1 : ∀ j d a, cutKeep S g j d a ≤ 1 := fun j d a => min_le_left _ _
  have cut := fun j d => cut_bounds (S.gauss.stateDist j) (S.gauss.measurable_ratio j (S.chal d 0))
    (S.gauss.ratio_nonneg j _) hg hs hμ0 (S.gauss.ratio_mean j _ h) (hμ j d)
  have hp : (turns S (cutKeep S g)).pass =
      ∫⁻ d, ∏ j, ∫⁻ a, ENNReal.ofReal (cutKeep S g j d a) ∂S.gauss.stateDist j ∂S.data :=
    lintegral_congr fun d => pass_at_turns hu hk h1 d
  have := hS.1
  refine ⟨ok_turns hS hk, fun j => ⟨fun tr _ p => if tr = List.replicate T true then
    others (cutKeep S g) j p.1 p.2.1 * g * S.gauss.pieceDensity j p.2.2 else 0, fun tr _ => ?_, ?_⟩, ?_⟩
  · beta_reduce
    split_ifs
    · exact (((measurable_others hk j).comp (measurable_fst.prodMk measurable_snd.fst)).mul_const g).mul
        ((S.gauss.measurable_pieceDensity j).comp measurable_snd.snd)
    · exact measurable_const
  · rw [hp, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun d => ?_
    have e : ∀ x, ∫⁻ u, ∑' tr, ∑ k, ∫⁻ z, ENNReal.ofReal (hell (S.density j (S.chal d k)
        ((turns S (cutKeep S g)).chance j d x tr k) u z) (if tr = List.replicate T true then
          others (cutKeep S g) j d x * g * S.gauss.pieceDensity j z else 0)) ∂volume ∂S.gauss.keyDist j =
        ENNReal.ofReal (others (cutKeep S g) j d x) * ∫⁻ a, ENNReal.ofReal (hell (cutKeep S g j d a)
          (g * S.gauss.ratio j (S.chal d 0) a)) ∂S.gauss.stateDist j := fun x => by
      refine Eq.trans (lintegral_congr fun u => ?_) (Gauss.Model.error_at
        (M := {S.gauss with acc := fun _ y => others (cutKeep S g) j d x * cutKeep S g j d (y j)}) h j (S.chal d 0)
        (fun _ => 0) (others_nonneg j d x) (g := g) fun a => by simp only [update_self]; rfl)
      rw [tsum_eq_single (List.replicate T true) fun tr ht => by
        simp [Setting.density, chance_turns hu h0 h1, ht, hell]]
      simp only [Fin.sum_univ_one, Setting.density, chance_turns hu h0 h1, if_true, Gauss.Model.passDensity, update_self]
      rfl
    refine (lintegral_congr e).trans_le ?_
    have hm : Measurable fun x => ENNReal.ofReal (others (cutKeep S g) j d x) :=
      ((measurable_others hk j).comp measurable_prodMk_left).ennreal_ofReal
    rw [lintegral_mul_const _ hm]
    change (∫⁻ x, ENNReal.ofReal (others (cutKeep S g) j d x) ∂S.play) * _ ≤ _
    rw [mean_others hu hk h1, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_left_comm]
    refine mul_le_mul_right ((cut j d).2.trans ((ENNReal.ofReal_le_ofReal he).trans ?_)) _
    rw [ENNReal.ofReal_mul hε]; exact mul_le_mul_right (cut j d).1 _
  · rw [hp]
    refine le_trans (by simp) (lintegral_mono (f := fun _ => ENNReal.ofReal (g - g ^ (s + 1) * μ) ^ T) fun d => ?_)
    exact le_trans (by simp) (Finset.prod_le_prod' (s := Finset.univ) fun j _ => (cut j d).1)

end LowerBounds.Reject.Talk
