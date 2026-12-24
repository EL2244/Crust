import LowerBounds.Reject.Talk.Proof.Rect
import LowerBounds.Reject.Talk.Proof.Error
import LowerBounds.Reject.Talk.Proof.Linear
import LowerBounds.Reject.Talk.Proof.Sum
/-! # The bound at fixed data

At fixed data each passing transcript is a product of one set for each party. The mean over what the coalition holds
leaves a bound for one party that is linear in its chance of sending the transcript, and the transcripts share one total. -/
noncomputable section
namespace LowerBounds.Reject.Talk
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State hell Weights level gain discount rarity)
open scoped ENNReal NNReal

variable {T R n J : ℕ} {D Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω]

theorem sum_lintegral_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    ∑ i ∈ s, ∫⁻ a, f i a ∂μ ≤ ∫⁻ a, ∑ i ∈ s, f i a ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (add_le_add_right ih _).trans (le_lintegral_add _ _)

theorem tsum_lintegral_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (f : ι → α → ℝ≥0∞) :
    ∑' i, ∫⁻ a, f i a ∂μ ≤ ∫⁻ a, ∑' i, f i a ∂μ := by
  rw [ENNReal.tsum_eq_iSup_sum]
  exact iSup_le fun s => (sum_lintegral_le μ s f).trans (lintegral_mono fun a => ENNReal.sum_le_tsum s)

namespace Setting
variable (S : Setting T R n J D Ω)

/-- The linear bound for one party and one view, after the mean over what the coalition holds. The chance `q x s` of
the view has the mean `b · m s` over `x`, for any measure on `x`. -/
theorem exists_view (j : Fin T) (c : Matrix (Fin n) (Fin n) ℝ) (h : S.gauss.PiecesOk) {τ K κ η : ℝ} {w : Fin R → ℝ}
    (hτ : 0 < τ) (hc1 : n * τ ≤ ∑ a, ∑ b, c a b ^ 2)
    (hc2 : ∀ v : Fin n → ℝ, ∑ b, (∑ a, c a b * v a) ^ 2 ≤ τ ^ 2 * ∑ a, v a ^ 2) (hw : Weights n τ w)
    (hs : ∀ r, 0 < w r → S.spread j r ≠ 0) (hK : 0 < K) (hκ : 0 < κ) (hκ2 : κ ≤ 2) (hη : 0 < η) :
    ∃ ν : Measure (State R n), ν Set.univ ≤ ENNReal.ofReal (S.gauss.kept j τ K κ w) ∧
      ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [SFinite μ] (q : X → State R n → ℝ≥0∞),
        (Measurable fun p : X × State R n => q p.1 p.2) → (∀ x s, q x s ≠ ∞) →
        ∀ (b : ℝ≥0∞) (m : State R n → ℝ≥0∞), Measurable m → (∀ s, ∫⁻ x, q x s ∂μ = b * m s) →
        ∀ G : X × Vec R n → ℝ, Measurable G →
        b * ∫⁻ s, m s ∂S.gauss.stateDist j ≤ ENNReal.ofReal (1 + η) * (b * ∫⁻ s, m s ∂ν) +
          ENNReal.ofReal ((1 + 1 / η) * (1 + √(rarity K)) ^ 2) *
            ∫⁻ x, ∫⁻ u, ∫⁻ z, ENNReal.ofReal (hell (S.density j c (q x) u z) (G (x, z)))
              ∂volume ∂S.gauss.keyDist j ∂μ := by
  obtain ⟨ν, hν, H⟩ := exists_measure S.gauss j c h hτ hc1 hc2 hw hs hK hκ hκ2
  refine ⟨ν, hν, fun X _ μ _ q hq hq1 b m hm hb G hG => ?_⟩
  have hback : Measurable fun p : (X × Vec R n) × Vec R n => (p.1.2, p.2 - S.gauss.mul c p.1.2) :=
    (S.gauss.measurable_back c).comp (measurable_snd.prodMk measurable_fst.snd)
  have hD : Measurable fun p : (X × Vec R n) × Vec R n => S.density j c (q p.1.1) p.1.2 p.2 :=
    ((S.gauss.measurable_pieceDensity j).comp hback.snd).mul
      (hq.comp (measurable_fst.fst.prodMk hback)).ennreal_toReal
  have hE : Measurable fun p : (X × Vec R n) × Vec R n =>
      ENNReal.ofReal (hell (S.density j c (q p.1.1) p.1.2 p.2) (G (p.1.1, p.2))) :=
    Gauss.measurable_hell hD (hG.comp (measurable_fst.fst.prodMk measurable_snd))
  have hDx : ∀ u z, Measurable fun x => S.density j c (q x) u z := fun u z =>
    measurable_const.mul (hq.comp measurable_prodMk_right).ennreal_toReal
  have hGx : ∀ z, Measurable fun x => G (x, z) := fun z => hG.comp measurable_prodMk_right
  have mean : ∀ u z, ∫⁻ x, ENNReal.ofReal (S.density j c (q x) u z) ∂μ =
      b * (ENNReal.ofReal (S.gauss.pieceDensity j (z - S.gauss.mul c u)) * m (u, z - S.gauss.mul c u)) := fun u z => by
    simp only [density, ENNReal.ofReal_mul (S.gauss.pieceDensity_nonneg j _), ENNReal.ofReal_toReal (hq1 _ _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hb, mul_left_comm]
  rw [Gauss.swap_three μ (S.gauss.keyDist j) volume
    (h := fun x u z => ENNReal.ofReal (hell (S.density j c (q x) u z) (G (x, z)))) hE]
  refine H hη hm b (fun z => ∫⁻ x, ENNReal.ofReal (G (x, z)) ∂μ)
    (Gauss.Model.measurable_section μ (h := fun x u z => ENNReal.ofReal (hell (S.density j c (q x) u z) (G (x, z)))) hE)
    (fun z u => ?_) fun z u => ?_
  · rw [← mean]; exact Gauss.sqrt_mix μ (hDx u z) (hGx z)
  · rw [← mean]
    simp_rw [Gauss.hell_comm _ (G _)]
    exact Gauss.sqrt_mix μ (hGx z) (hDx u z)

end Setting

namespace Setting
variable {S : Setting T R n J D Ω}

/-- The chance over `i`'s coins that what it holds lies in `A`, given its state. -/
def side (S : Setting T R n J D Ω) (i : Fin T) (A : Set (Hold R n Ω)) (s : State R n) : ℝ≥0∞ :=
  S.coins i (Prod.mk s ⁻¹' A)

theorem measurable_side (hS : S.Ok) (i : Fin T) {A : Set (Hold R n Ω)} (hA : MeasurableSet A) :
    Measurable (S.side i A) := by
  have := hS.2.1 i
  exact measurable_measure_prodMk_left hA

theorem side_le_one (hS : S.Ok) (i : Fin T) (A : Set (Hold R n Ω)) (s : State R n) : S.side i A s ≤ 1 := by
  have := hS.2.1 i
  exact prob_le_one

theorem lintegral_side (hS : S.Ok) (i : Fin T) {A : Set (Hold R n Ω)} (hA : MeasurableSet A) :
    ∫⁻ s, S.side i A s ∂S.gauss.stateDist i = (S.gauss.stateDist i).prod (S.coins i) A := by
  have := hS.2.1 i
  exact (Measure.prod_apply hA).symm

/-- The chance over `j`'s coins of a product of sides splits into the others' sides and `j`'s. -/
theorem coins_update (j : Fin T) (A : Fin T → Set (Hold R n Ω)) (x : Fin T → Hold R n Ω) (s : State R n) :
    S.coins j {ω | ∀ i, update x j (s, ω) i ∈ A i} =
      (∏ i, if i = j then 1 else (A i).indicator 1 (x i)) * S.side j (A j) s := by
  by_cases hx : ∀ i, i ≠ j → x i ∈ A i
  · rw [prod_eq_one fun i _ => by split_ifs with hi; exacts [rfl, Set.indicator_of_mem (hx i hi) _], one_mul]
    congr 1; ext ω
    refine ⟨fun h => by simpa using h j, fun h i => ?_⟩
    by_cases hi : i = j
    · subst hi; rw [update_self]; exact h
    · rw [update_of_ne hi]; exact hx i hi
  · obtain ⟨i, hi, hx⟩ : ∃ i, i ≠ j ∧ x i ∉ A i := by simpa using hx
    rw [prod_eq_zero (mem_univ i) (by rw [if_neg hi, Set.indicator_of_notMem hx]), zero_mul]
    refine measure_mono_null (t := ∅) (fun ω h => hx ?_) measure_empty
    simpa [update_of_ne hi] using h i

/-- The bound for one challenge and a countable family of disjoint events, each a product of sides or empty. -/
theorem family_le (hS : S.Ok) (c : Matrix (Fin n) (Fin n) ℝ) (h : S.gauss.PiecesOk) {τ K κ η : ℝ} {w : Fin R → ℝ}
    (hτ : 0 < τ) (hc1 : n * τ ≤ ∑ a, ∑ b, c a b ^ 2)
    (hc2 : ∀ v : Fin n → ℝ, ∑ b, (∑ a, c a b * v a) ^ 2 ≤ τ ^ 2 * ∑ a, v a ^ 2) (hw : Weights n τ w)
    (hs : ∀ j r, 0 < w r → S.spread j r ≠ 0) (hK : 0 < K) (hκ : 0 < κ) (hκ2 : κ ≤ 2) (hη : 0 < η)
    {V : Type} [Countable V] (E : V → (Fin T → Hold R n Ω) → Prop) (hdis : ∀ v v' x, E v x → E v' x → v = v')
    (a : V → Prop) (A : V → Fin T → Set (Hold R n Ω)) (hA : ∀ v i, MeasurableSet (A v i))
    (hE : ∀ v x, E v x ↔ a v ∧ ∀ i, x i ∈ A v i) {G : Fin T → V → (Fin T → Hold R n Ω) × Vec R n → ℝ}
    (hG : ∀ j v, Measurable (G j v)) :
    ∑' v, S.play {x | E v x} ≤ ∏ j, ENNReal.ofReal ((1 + η) * S.gauss.kept j τ K κ w) +
      ∑ j, ∑' v, ENNReal.ofReal ((1 + 1 / η) * (1 + √(rarity K)) ^ 2) * ∫⁻ x, ∫⁻ u, ∫⁻ z, ENNReal.ofReal
        (hell (S.density j c (fun s => S.coins j {ω | E v (update x j (s, ω))}) u z) (G j v (x, z)))
          ∂volume ∂S.gauss.keyDist j ∂S.play := by
  classical
  have hco := hS.2.1
  have hpl := prob_play hS
  choose ν hν H using fun j => S.exists_view j c h hτ hc1 hc2 hw (hs j) hK hκ hκ2 hη
  have fin : ∀ j, IsFiniteMeasure (ν j) := fun j => ⟨(hν j).trans_lt ENNReal.ofReal_lt_top⟩
  let b : V → ℝ≥0∞ := fun v => if a v then 1 else 0
  have hm := fun v i => measurable_side hS i (hA v i)
  have e1 : ∀ v, S.play {x | E v x} = b v * ∏ i, ∫⁻ s, S.side i (A v i) s ∂S.gauss.stateDist i := fun v => by
    simp only [b, hE]
    split_ifs with ha
    · simp only [ha, true_and, one_mul, lintegral_side hS _ (hA v _)]
      rw [play, ← Measure.pi_pi]; congr 1; ext x; simp
    · simp [ha]
  have e2 : ∀ j v x s, S.coins j {ω | E v (update x j (s, ω))} =
      b v * ((∏ i, if i = j then 1 else (A v i).indicator 1 (x i)) * S.side j (A v j) s) := fun j v x s => by
    simp only [b, hE]
    split_ifs with ha
    · simp only [ha, true_and, one_mul, coins_update]
    · simp [ha]
  have hI : ∀ j v i, Measurable fun y : Hold R n Ω => if i = j then (1 : ℝ≥0∞) else (A v i).indicator 1 y :=
    fun j v i => by split_ifs; exacts [measurable_const, measurable_one.indicator (hA v i)]
  have hI' : ∀ j v, Measurable fun x : Fin T → Hold R n Ω =>
      ∏ i, if i = j then (1 : ℝ≥0∞) else (A v i).indicator 1 (x i) := fun j v =>
    Finset.measurable_prod _ fun i _ => (hI j v i).comp (measurable_pi_apply i)
  simp_rw [e1]
  refine (sum_le S.gauss.stateDist ν (a := b) (m := fun v i => S.side i (A v i)) (fun v => ?_) hm
    (fun v i => side_le_one hS i _) (fun y => ?_) (ENNReal.ofReal (1 + η)) _ fun v j => H j _ S.play
      (fun x s => S.coins j {ω | E v (update x j (s, ω))}) ?_ (fun x s => measure_ne_top _ _) _ _ (hm v j) (fun s => ?_)
      (G j v) (hG j v)).trans (add_le_add_left (prod_le_prod' fun j _ => ?_) _)
  · simp only [b]; split_ifs <;> simp
  · have e3 : ∀ v, b v * ∏ i, S.side i (A v i) (y i) = Measure.pi S.coins {ω | E v fun i => (y i, ω i)} := fun v => by
      simp only [b, hE]
      split_ifs with ha
      · simp only [ha, true_and, one_mul, side]
        rw [← Measure.pi_pi]; congr 1; ext x; simp
      · simp [ha]
    simp_rw [e3]
    refine (tsum_measure_le_measure_univ (μ := Measure.pi S.coins)
      (s := fun v => {ω : Fin T → Ω | E v fun i => (y i, ω i)}) (fun v => MeasurableSet.nullMeasurableSet ?_) fun v v' hv =>
      Disjoint.aedisjoint (Set.disjoint_left.2 fun (ω : Fin T → Ω) h1 h2 =>
        hv (hdis v v' (fun i => (y i, ω i)) h1 h2))).trans
        (measure_univ (μ := Measure.pi S.coins)).le
    simp only [hE, Set.ofPred_and, Set.ofPred_forall]
    exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun i =>
      (measurable_const.prodMk (measurable_pi_apply i)) (hA v i))
  · simp_rw [e2]
    exact (((hI' j v).comp measurable_fst).mul ((hm v j).comp measurable_snd)).const_mul _
  · simp_rw [e2]
    rw [lintegral_const_mul _ ((hI' j v).mul_const _), lintegral_mul_const _ (hI' j v), ← mul_assoc, play,
      Gauss.lintegral_pi_prod _ (hI j v), ← mul_prod_erase _ _ (mem_univ j)]
    simp only [if_true, lintegral_const, measure_univ, one_mul]
    congr 2
    exact prod_congr rfl fun i hi => by
      simp only [if_neg (ne_of_mem_erase hi)]
      rw [lintegral_indicator_one (hA v i), lintegral_side hS i (hA v i)]
  · rw [ENNReal.ofReal_mul (by positivity)]; exact mul_le_mul_right (hν j) _

end Setting

namespace Plain
variable {P : Plain T R n J D Ω Msg}

/-- At fixed data, the chance of a pass is at most `J` times the product of the shares kept, plus the parties' errors. -/
theorem pass_at [Countable Msg] (hP : P.Ok) (h : P.gauss.PiecesOk) {τ K κ η : ℝ} {w : Fin R → ℝ} (hτ : 0 < τ)
    (hc : P.ChallengesOk τ) (hw : Weights n τ w) (hs : ∀ j r, 0 < w r → P.spread j r ≠ 0) (hK : 0 < K) (hκ : 0 < κ)
    (hκ2 : κ ≤ 2) (hη : 0 < η) {G : Fin T → List Msg → Fin J → D × (Fin T → Hold R n Ω) × Vec R n → ℝ}
    (hG : ∀ j v k, Measurable (G j v k)) (d : D) :
    P.play {x | ∃ tr k, P.Passes d x tr k} ≤ J * ∏ j, ENNReal.ofReal ((1 + η) * P.gauss.kept j τ K κ w) +
      ∑ j, ENNReal.ofReal ((1 + 1 / η) * (1 + √(rarity K)) ^ 2) * P.errorAt j (P.chance j) (G j) d := by
  choose a A hA hE using fun k tr => exists_sides hP d tr k
  have one := fun k => Setting.family_le hP.1 (P.chal d k) h hτ (hc d k).1 (hc d k).2 hw hs hK hκ hκ2 hη
    (fun tr x => P.Passes d x tr k) (fun _ _ _ h1 h2 => (h1.unique h2).1) (a k) (A k) (hA k) (hE k)
    (G := fun j v p => G j v k (d, p)) fun j v => (hG j v k).comp measurable_prodMk_left
  have e : {x | ∃ tr k, P.Passes d x tr k} = ⋃ k, ⋃ tr, {x | P.Passes d x tr k} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]; exact exists_comm
  rw [e]
  refine ((measure_iUnion_fintype_le _ _).trans (sum_le_sum fun k _ => (measure_iUnion_le _).trans (one k))).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_comm]
  refine add_le_add_right (sum_le_sum fun j _ => ?_) _
  simp_rw [ENNReal.tsum_mul_left]
  rw [← mul_sum, ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine mul_le_mul_right ((ENNReal.tsum_le_tsum fun v => (sum_lintegral_le _ _ _).trans
    (lintegral_mono fun x => sum_lintegral_le _ _ _)).trans ((tsum_lintegral_le _ _).trans
      (lintegral_mono fun x => tsum_lintegral_le _ _))) _

end Plain
end LowerBounds.Reject.Talk
