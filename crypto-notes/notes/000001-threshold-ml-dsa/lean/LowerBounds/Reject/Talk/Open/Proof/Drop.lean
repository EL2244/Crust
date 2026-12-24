import LowerBounds.Reject.Talk.Open.Statement
import LowerBounds.Reject.Talk.Proof.Rect
/-! # Dropping the transcript from the view cannot raise the error -/
noncomputable section
namespace LowerBounds.Reject.Talk
open MeasureTheory ProbabilityTheory Real Function Set
open LowerBounds.Reject.Gauss (Vec State hell)
open scoped ENNReal NNReal

theorem hell_tsum {ι : Type} {F : ι → ℝ} (G : ι → ℝ) (h0 : ∀ i, 0 ≤ F i) (hF : Summable F) :
    ENNReal.ofReal (hell (∑' i, F i) (∑' i, ENNReal.ofReal (G i)).toReal) ≤ ∑' i, ENNReal.ofReal (hell (F i) (G i)) := by
  by_cases ht : ∑' i, ENNReal.ofReal (hell (F i) (G i)) = ∞
  · rw [ht]; exact le_top
  have hn : ∀ i, 0 ≤ hell (F i) (G i) := fun i => sq_nonneg _
  have hH : Summable fun i => hell (F i) (G i) := by
    simpa only [ENNReal.toReal_ofReal (hn _)] using ENNReal.summable_toReal ht
  let g := fun i => max (G i) 0
  have g0 : ∀ i, 0 ≤ g i := fun i => le_max_right _ _
  have sg : ∀ i, √(G i) = √(g i) := fun i => by
    rcases le_total (G i) 0 with h | h
    · simp [g, h, sqrt_eq_zero_of_nonpos h]
    · simp [g, h]
  have eh : ∀ i, hell (F i) (G i) = F i + g i - 2 * (√(F i) * √(g i)) := fun i => by
    have := sq_sqrt (h0 i); have := sq_sqrt (g0 i)
    rw [hell, sg]; nlinarith
  have hg : Summable g := Summable.of_nonneg_of_le g0 (fun i => by
    have := sq_sqrt (h0 i); have := sq_sqrt (g0 i); have := eh i
    nlinarith [sq_nonneg (2 * √(F i) - √(g i))]) ((hF.mul_left 2).add (hH.mul_left 2))
  have hp : Summable fun i => √(F i) * √(g i) := Summable.of_nonneg_of_le (fun i => by positivity) (fun i => by
    have := sq_sqrt (h0 i); have := sq_sqrt (g0 i)
    nlinarith [sq_nonneg (√(F i) - √(g i)), h0 i, g0 i]) (hF.add hg)
  have eB : (∑' i, ENNReal.ofReal (G i)).toReal = ∑' i, g i := by
    rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
    exact tsum_congr fun i => ENNReal.toReal_ofReal'
  have cs : ∑' i, √(F i) * √(g i) ≤ √(∑' i, F i) * √(∑' i, g i) := hp.tsum_le_of_sum_le fun s =>
    (Real.sum_sqrt_mul_sqrt_le s h0 g0).trans (mul_le_mul (sqrt_le_sqrt (hF.sum_le_tsum s fun i _ => h0 i))
      (sqrt_le_sqrt (hg.sum_le_tsum s fun i _ => g0 i)) (sqrt_nonneg _) (sqrt_nonneg _))
  rw [eB, ← ENNReal.ofReal_tsum_of_nonneg hn hH]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [eh]
  rw [(hF.add hg).tsum_sub (hp.mul_left 2), hF.tsum_add hg, tsum_mul_left, hell]
  have := sq_sqrt (show 0 ≤ ∑' i, F i from tsum_nonneg h0); have := sq_sqrt (show 0 ≤ ∑' i, g i from tsum_nonneg g0)
  nlinarith

variable {T R n J : ℕ} {D Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω]

theorem responseKeyFree_of_keyFree [Countable Msg] {P : Plain T R n J D Ω Msg} (hP : P.Ok) {ε : ℝ} (hk : P.KeyFree ε) :
    P.ResponseKeyFree ε := fun j => by
  obtain ⟨G, hG, he⟩ := hk j
  have := hP.1.2.1 j
  refine ⟨fun _ k p => (∑' tr, ENNReal.ofReal (G tr k p)).toReal,
    fun _ k => (Measurable.ennreal_tsum fun tr => (hG tr k).ennreal_ofReal).ennreal_toReal, le_trans ?_ he⟩
  refine lintegral_mono fun d => lintegral_mono fun x => lintegral_mono fun u => ?_
  simp only [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine Finset.sum_le_sum fun k _ => ?_
  have hb : Measurable fun z : Vec R n => z - P.gauss.mul (P.chal d k) u := measurable_id.sub measurable_const
  have hm : ∀ tr, Measurable fun z => P.density j (P.chal d k) (P.chance j d x tr k) u z := fun tr => by
    have h1 : Measurable fun z : Vec R n => (d, x, (u, z - P.gauss.mul (P.chal d k) u)) :=
      measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk hb))
    have h2 := (Plain.measurable_chance hP j tr k).comp h1
    exact ((P.gauss.measurable_pieceDensity j).comp hb).mul h2.ennreal_toReal
  have hz : Measurable fun z : Vec R n => (d, x, z) := measurable_const.prodMk (measurable_const.prodMk measurable_id)
  refine le_trans (lintegral_mono fun z => ?_) (lintegral_tsum fun tr =>
    (Gauss.measurable_hell (hm tr) ((hG tr k).comp hz)).aemeasurable).le
  have e : ∀ s, P.coins j {ω | ∃ tr, P.Passes d (update x j (s, ω)) tr k} = ∑' tr, P.chance j d x tr k s := fun s => by
    rw [setOf_exists]
    refine measure_iUnion (fun a b hab => Set.disjoint_left.2 fun ω h1 h2 => hab (Plain.Passes.unique h1 h2).1) fun tr => ?_
    have h1 : Measurable fun ω : Ω => (d, update x j (s, ω)) :=
      measurable_const.prodMk ((measurable_update x).comp measurable_prodMk_left)
    exact h1 (Plain.measurableSet_passes hP tr k)
  have fin : ∀ s, ∑' tr, P.chance j d x tr k s ≠ ∞ := fun s => by rw [← e]; exact measure_ne_top _ _
  refine le_trans (le_of_eq ?_) (hell_tsum (F := fun tr => P.density j (P.chal d k) (P.chance j d x tr k) u z)
    (fun tr => G tr k (d, x, z)) (fun tr => mul_nonneg (P.gauss.pieceDensity_nonneg j _) ENNReal.toReal_nonneg)
    ((ENNReal.summable_toReal (fin _)).mul_left _))
  simp only [Setting.density, e, tsum_mul_left]
  rw [ENNReal.tsum_toReal_eq (f := fun tr => P.chance j d x tr k (u, z - P.gauss.mul (P.chal d k) u))
    fun tr => ENNReal.ne_top_of_tsum_ne_top (fin _) tr]

end LowerBounds.Reject.Talk
