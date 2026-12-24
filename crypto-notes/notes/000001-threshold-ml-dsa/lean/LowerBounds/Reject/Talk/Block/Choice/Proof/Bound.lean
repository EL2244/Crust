import LowerBounds.Reject.Talk.Block.Choice.Statement
import LowerBounds.Reject.Talk.Proof.Bound
import LowerBounds.Reject.Talk.Proof.Numbers
/-! # The bound when messages pick the split

For the transcripts that release attempt `k`, draw each party's piece of `k` as its state and all else as its coins. -/
noncomputable section
namespace LowerBounds.Reject.Talk.Block.Choice
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State hell Weights level gain discount rarity)
open scoped ENNReal NNReal

variable {T R n J : ℕ} {D Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω]

/-- Take the first coin as the piece that is never released, and draw the coins from the piece in the state. -/
def put (A : Plan T R n J Ω) (j : Fin T) (k : Fin J) (h : Hold R n (Vec R n × Ω)) : Hold R n Ω :=
  ((h.1.1, h.2.1), A.fill j k (h.1.2, h.2.2))

/-- The setting of attempt `k`, with all else that a party draws as its coins. -/
def seen (A : Plan T R n J Ω) (P : Plain T R n J D Ω Msg) (k : Fin J) : Setting T R n J D (Vec R n × Ω) where
  data := P.data
  chal := P.chal
  width := A.wd k
  share := A.sh k
  spread := P.spread
  coins j := (P.gauss.pieceDist j).prod (P.coins j)

variable {A : Plan T R n J Ω} {P : Plain T R n J D Ω Msg}

theorem measurable_put (hp : Pieces A P) (j : Fin T) (k : Fin J) : Measurable (put A j k) :=
  (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
    ((hp j k).measurable.comp (measurable_fst.snd.prodMk measurable_snd.snd))

theorem ok_seen (h : P.Ok) (k : Fin J) : (seen A P k).Ok := by
  have := h.1.2.1
  exact ⟨h.1.1, fun j => by unfold seen; infer_instance, h.1.2.2⟩

theorem preserving_put (hP : P.Ok) (hp : Pieces A P) (k : Fin J) (j : Fin T) :
    MeasurePreserving (put A j k) (((seen A P k).gauss.stateDist j).prod ((seen A P k).coins j))
      ((P.gauss.stateDist j).prod (P.coins j)) := by
  have := hP.1.2.1 j
  have hm := measurable_put hp j k
  refine ⟨hm, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  have e1 : (seen A P k).coins j = (P.gauss.pieceDist j).prod (P.coins j) := rfl
  have e2 : (seen A P k).gauss.stateDist j = (P.gauss.keyDist j).prod ((attempt A P k).gauss.pieceDist j) := rfl
  have hg : Measurable fun h => f (put A j k h) := hf.comp hm
  rw [lintegral_map hf hm, e1, e2, lintegral_prod _ hg.aemeasurable,
    lintegral_prod _ hg.lintegral_prod_right'.aemeasurable, lintegral_prod _ hf.aemeasurable, Gauss.Model.stateDist,
    lintegral_prod _ hf.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun u => ?_
  have a3 : Measurable fun p : (Vec R n × Vec R n) × Ω => f ((u, p.1.2), A.fill j k (p.1.1, p.2)) :=
    hf.comp ((measurable_const.prodMk measurable_fst.snd).prodMk
      ((hp j k).measurable.comp (measurable_fst.fst.prodMk measurable_snd)))
  calc _ = ∫⁻ a, ∫⁻ y, ∫⁻ ω, f ((u, y), A.fill j k (a, ω)) ∂P.coins j ∂P.gauss.pieceDist j
        ∂(attempt A P k).gauss.pieceDist j := by
        exact lintegral_congr fun a => lintegral_prod _ (hg.comp measurable_prodMk_left).aemeasurable
    _ = ∫⁻ y, ∫⁻ a, ∫⁻ ω, f ((u, y), A.fill j k (a, ω)) ∂P.coins j ∂(attempt A P k).gauss.pieceDist j
        ∂P.gauss.pieceDist j :=
        lintegral_lintegral_swap (f := fun a y => ∫⁻ ω, f ((u, y), A.fill j k (a, ω)) ∂P.coins j)
          a3.lintegral_prod_right'.aemeasurable
    _ = _ := by
        refine lintegral_congr fun y => ?_
        have b : Measurable fun ω => f ((u, y), ω) := hf.comp measurable_prodMk_left
        rw [← (hp j k).lintegral_comp b]
        exact (lintegral_prod _ (b.comp (hp j k).measurable).aemeasurable).symm

theorem measurable_chance [Countable Msg] (h : P.Ok) (hp : Pieces A P) (j : Fin T) (tr : List Msg) (k : Fin J) :
    Measurable fun p : D × (Fin T → Hold R n Ω) × State R n =>
      chance A P j p.1 p.2.1 tr k p.2.2 := by
  have := h.1.2.1 j
  have h1 : Measurable fun q : (D × (Fin T → Hold R n Ω) × State R n) ×
      (Vec R n × Ω) => update q.1.2.1 j (put A j k (q.1.2.2, q.2)) :=
    measurable_update'.comp (measurable_fst.snd.fst.prodMk
      ((measurable_put hp j k).comp (measurable_fst.snd.snd.prodMk measurable_snd)))
  exact measurable_measure_prodMk_left (ν := (P.gauss.pieceDist j).prod (P.coins j))
    ((measurable_fst.fst.prodMk h1) (Plain.measurableSet_passes h tr k))

theorem measurable_term [Countable Msg] (h : P.Ok) (hp : Pieces A P) (j : Fin T) (v : List Msg) (k : Fin J)
    {G : D × (Fin T → Hold R n Ω) × Vec R n → ℝ} (hG : Measurable G) :
    Measurable fun q : (D × (Fin T → Hold R n Ω)) × Vec R n => ∫⁻ z, ENNReal.ofReal
      (hell ((attempt A P k).density j (P.chal q.1.1 k) (chance A P j q.1.1 q.1.2 v k) q.2 z) (G (q.1.1, q.1.2, z))) := by
  have hm : Measurable fun q : ((D × (Fin T → Hold R n Ω)) × Vec R n) × Vec R n =>
      q.2 - (attempt A P k).gauss.mul (P.chal q.1.1.1 k) q.1.2 := measurable_snd.sub <|
    Measurable.of_eval fun rk => Finset.measurable_sum _ fun b _ =>
      ((h.1.2.2 k rk.2 b).comp measurable_fst.fst.fst).mul ((measurable_pi_apply (rk.1, b)).comp measurable_fst.snd)
  have a1 : Measurable fun q : ((D × (Fin T → Hold R n Ω)) × Vec R n) × Vec R n =>
      (q.1.1.1, q.1.1.2, (q.1.2, q.2 - (attempt A P k).gauss.mul (P.chal q.1.1.1 k) q.1.2)) :=
    measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk hm))
  have a2 : Measurable fun q : ((D × (Fin T → Hold R n Ω)) × Vec R n) × Vec R n =>
      (q.1.1.1, q.1.1.2, q.2) := measurable_fst.fst.fst.prodMk (measurable_fst.fst.snd.prodMk measurable_snd)
  have a3 := Gauss.measurable_hell ((((attempt A P k).gauss.measurable_pieceDensity j).comp hm).mul
    ((measurable_chance (A := A) h hp j v k).comp a1).ennreal_toReal) (hG.comp a2)
  exact a3.lintegral_prod_right'

/-- The error of a simulation at the data `d`. -/
def errorAt (A : Plan T R n J Ω) (P : Plain T R n J D Ω Msg) (j : Fin T)
    (G : List Msg → Fin J → D × (Fin T → Hold R n Ω) × Vec R n → ℝ) (d : D) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ u, ∑' tr, ∑ k, ∫⁻ z,
    ENNReal.ofReal (hell ((attempt A P k).density j (P.chal d k) (chance A P j d x tr k) u z) (G tr k (d, x, z)))
      ∂volume ∂P.gauss.keyDist j ∂P.play

theorem measurable_errorAt [Countable Msg] (h : P.Ok) (hp : Pieces A P) (j : Fin T)
    {G : List Msg → Fin J → D × (Fin T → Hold R n Ω) × Vec R n → ℝ}
    (hG : ∀ v k, Measurable (G v k)) : Measurable (errorAt A P j G) := by
  have := Setting.prob_play h.1
  have h1 : Measurable fun q : (D × (Fin T → Hold R n Ω)) × Vec R n => ∑' v, ∑ k, ∫⁻ z, ENNReal.ofReal
      (hell ((attempt A P k).density j (P.chal q.1.1 k) (chance A P j q.1.1 q.1.2 v k) q.2 z) (G v k (q.1.1, q.1.2, z))) :=
    Measurable.tsum fun v => Finset.measurable_sum univ fun k _ => measurable_term (A := A) h hp j v k (hG v k)
  have h2 : Measurable fun q : D × (Fin T → Hold R n Ω) => ∫⁻ u, ∑' v, ∑ k, ∫⁻ z, ENNReal.ofReal
      (hell ((attempt A P k).density j (P.chal q.1 k) (chance A P j q.1 q.2 v k) u z) (G v k (q.1, q.2, z)))
        ∂volume ∂P.gauss.keyDist j := h1.lintegral_prod_right'
  exact h2.lintegral_prod_right'

theorem pass_at [Countable Msg] (hP : P.Ok) (hp : Pieces A P) (h : ∀ k, (attempt A P k).gauss.PiecesOk) {τ K η : ℝ}
    {κ : Fin J → ℝ} {w : Fin J → Fin R → ℝ} (hτ : 0 < τ) (hc : P.ChallengesOk τ) (hw : ∀ k, Weights n τ (w k))
    (hs : ∀ k j r, 0 < w k r → P.spread j r ≠ 0) (hK : 0 < K) (hκ : ∀ k, 0 < κ k) (hκ2 : ∀ k, κ k ≤ 2) (hη : 0 < η)
    {G : Fin T → List Msg → Fin J → D × (Fin T → Hold R n Ω) × Vec R n → ℝ}
    (hG : ∀ j v k, Measurable (G j v k)) (d : D) :
    P.play {x | ∃ tr k, P.Passes d x tr k} ≤
      ∑ k, ∏ j, ENNReal.ofReal ((1 + η) * (attempt A P k).gauss.kept j τ K (κ k) (w k)) +
      ∑ j, ENNReal.ofReal ((1 + 1 / η) * (1 + √(rarity K)) ^ 2) * errorAt A P j (G j) d := by
  choose a B hB hE using fun k tr => Plain.exists_sides hP d tr k
  have hco := hP.1.2.1
  have hco' := fun k => (ok_seen (A := A) hP k).2.1
  let σ : Fin J → (Fin T → Hold R n (Vec R n × Ω)) → Fin T → Hold R n Ω :=
    fun k x i => put A i k (x i)
  have hσ : ∀ k, MeasurePreserving (σ k) (seen A P k).play P.play := fun k =>
    measurePreserving_pi _ _ fun i => preserving_put hP hp k i
  have hu : ∀ k x j y, σ k (update x j y) = update (σ k x) j (put A j k y) := fun k x j y =>
    funext fun i => apply_update (fun i => put A i k) x j y i
  have one := fun k => Setting.family_le (S := seen A P k) (ok_seen hP k) (P.chal d k) (h k) hτ (hc d k).1 (hc d k).2
    (hw k) (hs k) hK (hκ k) (hκ2 k) hη (fun tr x => P.Passes d (σ k x) tr k) (fun _ _ _ h1 h2 => (h1.unique h2).1) (a k)
    (fun tr i => put A i k ⁻¹' B k tr i) (fun tr i => measurable_put hp i k (hB k tr i))
    (fun tr x => hE k tr (σ k x)) (G := fun j v p => G j v k (d, σ k p.1, p.2)) fun j v =>
      (hG j v k).comp (measurable_const.prodMk (((hσ k).measurable.comp measurable_fst).prodMk measurable_snd))
  have e : {x | ∃ tr k, P.Passes d x tr k} = ⋃ k, ⋃ tr, {x | P.Passes d x tr k} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]; exact exists_comm
  have e1 : ∀ k tr, P.play {x | P.Passes d x tr k} = (seen A P k).play {x | P.Passes d (σ k x) tr k} := fun k tr =>
    ((hσ k).measure_preimage
      (measurable_prodMk_left (Plain.measurableSet_passes hP tr k)).nullMeasurableSet).symm
  have e2 : ∀ j v k, ∫⁻ x, ∫⁻ u, ∫⁻ z, ENNReal.ofReal (hell ((attempt A P k).density j (P.chal d k)
      (chance A P j d (σ k x) v k) u z) (G j v k (d, σ k x, z))) ∂volume ∂P.gauss.keyDist j ∂(seen A P k).play =
      ∫⁻ x, ∫⁻ u, ∫⁻ z, ENNReal.ofReal (hell ((attempt A P k).density j (P.chal d k)
      (chance A P j d x v k) u z) (G j v k (d, x, z))) ∂volume ∂P.gauss.keyDist j ∂P.play := fun j v k => by
    have a1 := (measurable_term (A := A) hP hp j v k (hG j v k)).lintegral_prod_right' (ν := P.gauss.keyDist j)
    exact (hσ k).lintegral_comp (a1.comp (measurable_prodMk_left (x := d)))
  rw [e]
  refine ((measure_iUnion_fintype_le _ _).trans (sum_le_sum fun k _ => (measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum fun tr => (e1 k tr).le).trans (one k)))).trans ?_
  rw [sum_add_distrib]
  refine add_le_add le_rfl (sum_comm.trans_le (sum_le_sum fun j _ => ?_))
  simp_rw [ENNReal.tsum_mul_left, hu]
  rw [← mul_sum, ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine mul_le_mul_right ((ENNReal.tsum_le_tsum fun v => (sum_le_sum fun k _ => (e2 j v k).le).trans
    ((sum_lintegral_le _ _ _).trans (lintegral_mono fun x => sum_lintegral_le _ _ _))).trans
      ((tsum_lintegral_le _ _).trans (lintegral_mono fun x => tsum_lintegral_le _ _))) _

theorem menu_holds : Menu := by
  intro T R n J C D Ω Msg _ _ _ _ μ _ A P τ ε K κ hτ hε hK hTx hQ hk
  set x := gain ε K with hxd
  have hx0 : 0 < x := mul_pos (sqrt_pos.2 hε) (by positivity)
  have hT1 : 0 < 1 - T * x := sub_pos.2 hTx
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp [Plain.pass]
  have hp1 : ∀ a, (P a).pass ≤ 1 := fun a => Plain.pass_le_one (hQ a).1
  have h1 : ∫⁻ a, (P a).pass ∂μ ≤ 1 := (lintegral_mono hp1).trans (by simp)
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact h1.trans (ENNReal.one_le_ofReal.2 (by simpa using Nat.succ_le_of_lt hJ))
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hx1 : 0 < 1 - x := by nlinarith
  by_cases h0 : ∃ k, κ k ≤ 0
  · obtain ⟨k, hk0⟩ := h0
    refine h1.trans (ENNReal.one_le_ofReal.2 (le_trans ?_ (single_le_sum (f := fun k =>
      (exp (-κ k) / (1 - x)) ^ T / (1 - T * x)) (fun k _ => by positivity) (mem_univ k))))
    rw [one_le_div hT1]
    exact (sub_le_self _ (by positivity)).trans (one_le_pow₀ ((one_le_div hx1).2
      ((sub_le_self _ hx0.le).trans (one_le_exp (neg_nonneg.2 hk0)))))
  have hκ : ∀ k, 0 < κ k := fun k => not_le.1 fun h => h0 ⟨k, h⟩
  choose w b₀ hw hW hκb using fun a k => ((hQ a).2.2.2 k).2.2.2
  have hb : ∀ a k, b₀ a k ≠ 0 := fun a k h0 => by have := hκb a k; rw [h0] at this; simp at this; linarith [hκ k]
  have hL := Gauss.level_pos hK
  have hη : 0 < x / (1 - x) := by positivity
  have hkept : ∀ a k j, 0 ≤ (attempt (A a) (P a) k).gauss.kept j τ K (κ k) (w a k) := fun a k j => by
    have := (attempt (A a) (P a) k).gauss.inverse_nonneg j hτ (hw a k)
    have := hκ k
    unfold Gauss.Model.kept; positivity
  choose G hG hm herr using hk
  set lam := (1 + 1 / (x / (1 - x))) * (1 + √(rarity K)) ^ 2 with hlam
  have hl' : lam * ε = x := by
    have : (1 + √(rarity K)) ^ 2 * ε = x ^ 2 := by rw [hxd, gain, mul_pow, sq_sqrt hε.le]; ring
    rw [hlam, mul_assoc, this]; field_simp; ring
  have hρ : ∀ a k, ∏ j, ENNReal.ofReal ((1 + x / (1 - x)) * (attempt (A a) (P a) k).gauss.kept j τ K (κ k) (w a k)) ≤
      ENNReal.ofReal ((exp (-κ k) / (1 - x)) ^ T) := fun a k => by
    rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => mul_nonneg (by positivity) (hkept a k j)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, show 1 + x / (1 - x) = 1 / (1 - x) by field_simp; ring,
      div_eq_mul_one_div (exp _), mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Gauss.Model.prod_kept_le ((hQ a).2.2.2 k).1 hτ (hw a k) (hW a k) hK (hκ k) (hκb a k)) (by positivity)
  have main := mean_le μ (univ : Finset (Fin T)) (p := fun a => (P a).pass) hp1
    (err := fun j a => simError (A a) (P a) j (G j a)) (fun j _ => hm j)
    (b := ∑ k, (exp (-κ k) / (1 - x)) ^ T) (lam := lam) (by positivity) (by positivity) hε.le
    (by rwa [hl', card_univ, Fintype.card_fin]) (fun a => ?_) fun j _ => herr j
  · rw [hl', card_univ, Fintype.card_fin, sum_div] at main
    exact main
  obtain ⟨ho, hp, hc, hA⟩ := hQ a
  have := ho.1.1
  have me := fun j => measurable_errorAt (A := A a) ho hp j (hG j a)
  refine (lintegral_mono (pass_at ho hp (fun k => (hA k).1) hτ hc (hw a)
    (fun k => Gauss.Model.spread_ne (hb a k) (hW a k)) hK hκ (fun k => (hA k).2.2.1) hη (G := fun j => G j a)
      fun j => hG j a)).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_finsetSum _ fun j _ => (me j).const_mul _]
  refine add_le_add ?_ (sum_le_sum fun j _ => (lintegral_const_mul _ (me j)).le)
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
  exact sum_le_sum fun k _ => hρ a k

theorem sumBound_holds : SumBound := by
  intro T R n J D Ω Msg _ _ _ A P τ ε K κ hτ hε hK hTx hQ hk
  simpa using menu_holds T R n J Unit D Ω Msg (Measure.dirac ()) (fun _ => A) (fun _ => P) τ ε K κ hτ hε hK hTx
    (fun _ => hQ) fun j => let ⟨G, hG, he⟩ := hk j; ⟨fun _ => G, fun _ => hG, measurable_const, by simpa using he⟩

theorem lowerBound_holds : LowerBound := by
  intro T R n J D Ω Msg _ _ _ A P τ ε K κ hτ hε hK hTx hQ hk
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
    sumBound_holds T R n J D Ω Msg A P τ ε K (fun _ => κ) hτ hε hK hTx hQ hk

theorem needs {T N : ℕ} {s κ : ℝ} (hT : T * (0.009338 : ℝ) < 1) (hs : s ^ 2 ≤ 0.96465 * T) (h0 : 0 ≤ κ) (h2 : κ ≤ 2)
    (hκ : κ ≤ level 8 * s * 0.020277) (hN : 0 < N)
    (hc : (N : ℝ) ≤ ((∑ i ∈ range 9, κ ^ i / i.factorial) * (1 - 0.009338)) ^ T * (1 - T * 0.009338)) : Needs T N := by
  intro J D Ω Msg _ _ _ A P hP hp h hk
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hT' : (T : ℝ) * gain (1 / 2 ^ 64) 8 ≤ T * 0.009338 :=
    mul_le_mul_of_nonneg_left Gauss.gain_eight (Nat.cast_nonneg _)
  refine (lowerBound_holds T 11 256 J D Ω Msg A P 49 (1 / 2 ^ 64) 8 κ (by norm_num) (by norm_num) (by norm_num)
    (hT'.trans_lt hT) ⟨hP, hp, fun d k => (h k).challengesOk d k, fun k => ⟨(h k).1, h0, h2, _, _, Gauss.weights65,
      (h k).wide, kappa_le (s := s) (Nat.cast_nonneg _) hs hκ⟩⟩ hk).trans ?_
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (bound_le_count (Nat.cast_nonneg _) h0 hN' hT hc)
    (Nat.cast_nonneg J))).trans (le_of_eq ?_)
  rw [mul_one_div, ENNReal.ofReal_div_of_pos hN', ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

theorem attemptsMldsa65_holds : AttemptsMldsa65 := by
  refine ⟨needs (s := 2.94649) (κ := 0.4852) ?_ ?_ ?_ ?_ ?_ ?_ ?_, needs (s := 3.5412) (κ := 0.5831) ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    needs (s := 4.04957) (κ := 0.66685) ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
  norm_num [sum_range_succ, Nat.factorial, level]

end LowerBounds.Reject.Talk.Block.Choice
