import LowerBounds.Reject.Talk.Check.Proof.Family
import LowerBounds.Reject.Talk.Proof.Numbers
/-! # The bound with a check on the responses -/
noncomputable section
namespace LowerBounds.Reject.Talk.Check
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State hell Weights level gain discount rarity)
open scoped ENNReal NNReal

variable {T R n J : ℕ} {D Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω]

namespace ThenCheck
variable {P : ThenCheck T R n J D Ω Msg}

theorem pass_le_one (hP : P.Ok) : P.pass ≤ 1 := by
  have := hP.1.1.1
  have := Setting.prob_play hP.1.1
  exact (lintegral_mono fun d => prob_le_one).trans (by simp)

theorem measurableSet_passes [Countable Msg] (hP : P.Ok) (tr : List Msg) (k : Fin J) :
    MeasurableSet {p : D × (Fin T → Hold R n Ω) | P.Passes p.1 p.2 tr k} := by
  have hm : Measurable fun p : D × (Fin T → Hold R n Ω) =>
      (p.1, fun i => (p.2 i).1.2 + P.gauss.mul (P.chal p.1 k) (p.2 i).1.1) := by
    refine measurable_fst.prodMk (Measurable.of_eval fun i => ?_)
    have hi : Measurable fun p : D × (Fin T → Hold R n Ω) => (p.2 i).1 := ((measurable_pi_apply i).comp measurable_snd).fst
    exact hi.snd.add (Measurable.of_eval fun rk => Finset.measurable_sum _ fun b _ =>
      ((hP.1.1.2.2 k rk.2 b).comp measurable_fst).mul ((measurable_pi_apply (rk.1, b)).comp hi.fst))
  exact (Plain.measurableSet_passes hP.1 tr k).inter (hm (hP.2 tr))

theorem measurable_chance [Countable Msg] (hP : P.Ok) (j : Fin T) (tr : List Msg) (k : Fin J) :
    Measurable fun p : D × (Fin T → Hold R n Ω) × State R n => P.chance j p.1 p.2.1 tr k p.2.2 := by
  have := hP.1.1.2.1 j
  have h1 : Measurable fun q : (D × (Fin T → Hold R n Ω) × State R n) × Ω => update q.1.2.1 j (q.1.2.2, q.2) :=
    measurable_update'.comp (measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.prodMk measurable_snd))
  have h2 := (measurable_fst.fst.prodMk h1) (measurableSet_passes hP tr k)
  exact measurable_measure_prodMk_left (ν := P.coins j) h2

/-- At fixed data, the chance of a pass is at most `J` times the product of the shares kept, plus the parties' errors. -/
theorem pass_at [Countable Msg] (hP : P.Ok) (h : P.gauss.PiecesOk) {τ K κ η : ℝ} {w : Fin R → ℝ} (hτ : 0 < τ)
    (hc : P.ChallengesOk τ) (hw : Weights n τ w) (hs : ∀ j r, 0 < w r → P.spread j r ≠ 0) (hK : 0 < K) (hκ : 0 < κ)
    (hκ2 : κ ≤ 2) (hη : 0 < η) {G : Fin T → List Msg → Fin J → D × (Fin T → Hold R n Ω) × Vec R n → ℝ}
    (hG : ∀ j v k, Measurable (G j v k)) (d : D) :
    P.play {x | ∃ tr k, P.Passes d x tr k} ≤ J * ∏ j, ENNReal.ofReal ((1 + η) * P.gauss.kept j τ K κ w) +
      ∑ j, ENNReal.ofReal ((1 + 1 / η) * (1 + √(rarity K)) ^ 2) * P.errorAt j (P.chance j) (G j) d := by
  choose a A hA hE using fun k tr => Plain.exists_sides hP.1 d tr k
  have one := fun k => family_le hP.1.1 (P.chal d k) h hτ (hc d k).1 (hc d k).2 hw hs hK hκ hκ2 hη
    (fun tr x => P.toPlain.Passes d x tr k) (fun _ _ _ h1 h2 => (h1.unique h2).1) (a k) (A k) (hA k) (hE k)
    (P.check d) (fun tr => measurable_prodMk_left (hP.2 tr))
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

end ThenCheck

theorem lowerBound_holds : LowerBound := by
  intro T R n J D Ω Msg _ _ _ P τ ε b₀ K κ w hP h hτ hc hw hW hε hk hK hTx hκ0 hκ2 hκb
  set x := gain ε K with hxd
  have hx0 : 0 < x := mul_pos (sqrt_pos.2 hε) (by positivity)
  have hT1 : 0 < 1 - T * x := sub_pos.2 hTx
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp [ThenCheck.pass]
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have h1 : P.pass ≤ 1 := ThenCheck.pass_le_one hP
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact h1.trans (ENNReal.one_le_ofReal.2 (by simpa using hJ1))
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hx1 : 0 < 1 - x := by nlinarith
  rcases hκ0.eq_or_lt with rfl | hκ
  · refine h1.trans (ENNReal.one_le_ofReal.2 (one_le_mul_of_one_le_of_one_le hJ1 ?_))
    rw [one_le_div hT1, neg_zero, exp_zero]
    exact (sub_le_self _ (by positivity)).trans (one_le_pow₀ ((one_le_div hx1).2 (by linarith)))
  have hb : b₀ ≠ 0 := by rintro rfl; simp at hκb; linarith
  have hL := Gauss.level_pos hK
  have hη : 0 < x / (1 - x) := by positivity
  have hkept : ∀ j, 0 ≤ P.gauss.kept j τ K κ w := fun j => by
    have := P.gauss.inverse_nonneg j hτ hw
    unfold Gauss.Model.kept; positivity
  choose G hG herr using hk
  set lam := (1 + 1 / (x / (1 - x))) * (1 + √(rarity K)) ^ 2 with hlam
  have hl' : lam * ε = x := by
    have : (1 + √(rarity K)) ^ 2 * ε = x ^ 2 := by rw [hxd, gain, mul_pow, sq_sqrt hε.le]; ring
    rw [hlam, mul_assoc, this]; field_simp; ring
  have hρ : ∏ j, ENNReal.ofReal ((1 + x / (1 - x)) * P.gauss.kept j τ K κ w) ≤
      ENNReal.ofReal ((exp (-κ) / (1 - x)) ^ T) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => mul_nonneg (by positivity) (hkept j)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, show 1 + x / (1 - x) = 1 / (1 - x) by field_simp; ring,
      div_eq_mul_one_div (exp _), mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (Gauss.Model.prod_kept_le h hτ hw hW hK hκ hκb) (by positivity)
  have := hP.1.1.1
  have := Setting.prob_play hP.1.1
  have main := mean_le P.data (univ : Finset (Fin T)) (p := fun d => P.play {x | ∃ tr k, P.Passes d x tr k})
    (fun d => prob_le_one) (err := fun j => P.errorAt j (P.chance j) (G j))
    (fun j _ => Setting.measurable_errorAt hP.1.1 j (ThenCheck.measurable_chance hP j) (hG j))
    (b := J * (exp (-κ) / (1 - x)) ^ T) (lam := lam) (by positivity) (by positivity) hε.le
    (by rwa [hl', card_univ, Fintype.card_fin]) (fun d => ?_) fun j _ => herr j
  · rw [hl', card_univ, Fintype.card_fin, mul_div_assoc] at main
    exact main
  refine (ThenCheck.pass_at hP h hτ hc hw (Gauss.Model.spread_ne hb hW) hK hκ hκ2 hη hG d).trans (add_le_add_left ?_ _)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg J), ENNReal.ofReal_natCast]
  exact mul_le_mul_right hρ _

theorem checked65_le [Countable Msg] {P : ThenCheck T 11 256 1 D Ω Msg} (hP : P.Ok)
    (h : Mldsa65 P.toSetting) (hk : P.KeyFree (1 / 2 ^ 64)) {s κ : ℝ} {N : ℕ} (hs : s ^ 2 ≤ 0.96465 * T) (hκ0 : 0 ≤ κ)
    (hκ2 : κ ≤ 2) (hκ : κ ≤ level 8 * s * 0.020277) (hN : 0 < N) (hT : T * (0.009338 : ℝ) < 1)
    (hc : N ≤ ((∑ i ∈ range 9, κ ^ i / i.factorial) * (1 - 0.009338)) ^ T * (1 - T * 0.009338)) :
    P.pass ≤ 1 / (N : ℝ≥0∞) := by
  have hT' : T * gain (1 / 2 ^ 64) 8 ≤ T * 0.009338 := mul_le_mul_of_nonneg_left Gauss.gain_eight (Nat.cast_nonneg T)
  refine (lowerBound_holds T 11 256 1 D Ω Msg P 49 (1 / 2 ^ 64) 0.020277 8 κ Gauss.weight65 hP h.1 (by norm_num)
    h.challengesOk Gauss.weights65
    h.wide (by norm_num) hk (by norm_num) (hT'.trans_lt hT) hκ0 hκ2 (kappa_le (Nat.cast_nonneg T) hs hκ)).trans ?_
  rw [← ofReal_one_div hN, Nat.cast_one, one_mul]
  exact ENNReal.ofReal_le_ofReal (bound_le_count (Nat.cast_nonneg T) hκ0 (by exact_mod_cast hN) hT hc)

theorem attemptsMldsa65_holds : AttemptsMldsa65 := by
  refine fun D Ω Msg _ _ _ => ⟨fun P hP h hk => ?_, fun P hP h hk => ?_, fun P hP h hk => ?_⟩
  · refine checked65_le hP h hk (s := 2.94649) (κ := 0.4852) (N := 66) (by norm_num) (by norm_num) (by norm_num)
      (by unfold level; norm_num) (by norm_num) (by norm_num) ?_
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num
  · refine checked65_le hP h hk (s := 3.5412) (κ := 0.5831) (N := 1500) (by norm_num) (by norm_num) (by norm_num)
      (by unfold level; norm_num) (by norm_num) (by norm_num) ?_
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num
  · refine checked65_le hP h hk (s := 4.04957) (κ := 0.66685) (N := 60000) (by norm_num) (by norm_num)
      (by norm_num) (by unfold level; norm_num) (by norm_num) (by norm_num) ?_
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num

/-- A simulation of the protocol serves after the check: it drops the responses that fail. -/
theorem transfer_holds : Transfer := by
  classical
  intro T R n J D Ω Msg _ _ P ε₀ ε hP hk h j
  obtain ⟨G, hG, he⟩ := hk j
  refine ⟨fun tr k p => if update (resp P.toSetting (P.chal p.1 k) p.2.1) j p.2.2 ∈ P.check p.1 tr then G tr k p else 0,
    fun tr k => Measurable.ite ?_ (hG tr k) measurable_const, le_trans ?_ (he.trans h)⟩
  · have h1 : Measurable fun p : D × (Fin T → Hold R n Ω) × Vec R n => resp P.toSetting (P.chal p.1 k) p.2.1 := by
      refine Measurable.of_eval fun i => ?_
      have hi : Measurable fun p : D × (Fin T → Hold R n Ω) × Vec R n => (p.2.1 i).1 :=
        ((measurable_pi_apply i).comp measurable_snd.fst).fst
      exact hi.snd.add (Measurable.of_eval fun rk => Finset.measurable_sum _ fun b _ =>
        ((hP.1.1.2.2 k rk.2 b).comp measurable_fst).mul ((measurable_pi_apply (rk.1, b)).comp hi.fst))
    have h2 : Measurable fun p : D × (Fin T → Hold R n Ω) × Vec R n =>
        update (resp P.toSetting (P.chal p.1 k) p.2.1) j p.2.2 := measurable_update'.comp (h1.prodMk measurable_snd.snd)
    exact (measurable_fst.prodMk h2) (hP.2 tr)
  refine lintegral_mono fun d => lintegral_mono fun x => lintegral_mono fun u => ENNReal.tsum_le_tsum fun tr =>
    Finset.sum_le_sum fun k _ => lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
  have e : P.chance j d x tr k (u, z - P.gauss.mul (P.chal d k) u) =
      P.coins j {ω | P.toPlain.Passes d (update x j ((u, z - P.gauss.mul (P.chal d k) u), ω)) tr k ∧
        update (resp P.toSetting (P.chal d k) x) j z ∈ P.check d tr} := by
    refine congrArg (P.coins j) (Set.ext fun ω => and_congr_right' ?_)
    rw [← resp_update (S := P.toSetting) (P.chal d k) x j u z ω]; rfl
  simp only [Setting.density, e]
  split_ifs with hc
  · simp only [hc, and_true]; rfl
  · simp only [hc, and_false, Set.ofPred_false, measure_empty, ENNReal.toReal_zero, mul_zero, hell, sub_self]
    simpa using sq_nonneg _

theorem shownFirst_holds : ShownFirst := by
  intro T R n J D Ω Msg _ _ _ P E τ ε b₀ K κ w h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  refine le_trans (lintegral_mono fun d => measure_mono ?_)
    (manyChallenges_holds T R n J D Ω Msg P τ ε b₀ K κ w h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13)
  rintro x ⟨tr, k, h, -⟩
  exact ⟨tr, k, h⟩

end LowerBounds.Reject.Talk.Check
