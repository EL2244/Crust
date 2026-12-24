import LowerBounds.Reject.Talk.Block.Statement
import LowerBounds.Reject.Talk.Proof.Bound
import LowerBounds.Reject.Talk.Proof.Numbers
/-! # The bound for a block of attempts

For the transcripts that release attempt `k`, exchange each party's piece of attempt `k` with the piece in its state. The
exchange keeps the distribution, and the other pieces count as coins. -/
noncomputable section
namespace LowerBounds.Reject.Talk.Block
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State hell Weights level gain discount rarity)
open scoped ENNReal NNReal

variable {T R n J M : ℕ} {D Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω]

theorem measurable_swap (k : Fin M) : Measurable (swap (R := R) (n := n) (Ω := Ω) k) :=
  (measurable_fst.fst.prodMk ((measurable_pi_apply k).comp measurable_snd.fst)).prodMk
    ((measurable_update'.comp (measurable_snd.fst.prodMk measurable_fst.snd)).prodMk measurable_snd.snd)

omit [MeasurableSpace Ω] in
theorem swap_swap (k : Fin M) (h : Hold R n ((Fin M → Vec R n) × Ω)) : swap k (swap k h) = h := by simp [swap]

theorem lintegral_exchange {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (k : Fin J)
    {f : X × (Fin J → X) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, ∫⁻ ys, f (ys k, update ys k y) ∂(Measure.pi fun _ => μ) ∂μ = ∫⁻ y, ∫⁻ ys, f (y, ys) ∂(Measure.pi fun _ => μ) ∂μ := by
  have e : ∀ {g : (Fin J → X) → ℝ≥0∞}, Measurable g → ∫⁻ ys, g ys ∂(Measure.pi fun _ => μ) =
      ∫⁻ a, ∫⁻ ys, g (update ys k a) ∂(Measure.pi fun _ => μ) ∂μ := fun hg => by
    rw [← Gauss.lintegral_update (fun _ => μ) k μ hg, update_eq_self_iff.2 rfl]
  have h1 : ∀ y, Measurable fun ys : Fin J → X => f (ys k, update ys k y) := fun y =>
    hf.comp ((measurable_pi_apply k).prodMk measurable_update_left)
  have h2 : ∀ y, Measurable fun ys : Fin J → X => f (y, ys) := fun y => hf.comp measurable_prodMk_left
  have h3 : Measurable fun p : (X × X) × (Fin J → X) => f (p.1.2, update p.2 k p.1.1) :=
    hf.comp (measurable_fst.snd.prodMk (measurable_update'.comp (measurable_snd.prodMk measurable_fst.fst)))
  simp_rw [fun y => e (h1 y), fun y => e (h2 y), update_self, update_idem]
  exact lintegral_lintegral_swap (f := fun y a => ∫⁻ ys, f (a, update ys k y) ∂(Measure.pi fun _ => μ))
    h3.lintegral_prod_right'.aemeasurable

variable {P : Plain T R n J D ((Fin M → Vec R n) × Ω) Msg}

theorem preserving_swap (hp : Pieces P) (k : Fin M) (j : Fin T) :
    MeasurePreserving (swap k) ((P.gauss.stateDist j).prod (P.coins j)) ((P.gauss.stateDist j).prod (P.coins j)) := by
  obtain ⟨ν, hν⟩ := hp
  have := (hν j).1
  refine ⟨measurable_swap k, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  have e : ∀ {g : Hold R n ((Fin M → Vec R n) × Ω) → ℝ≥0∞}, Measurable g →
      ∫⁻ h, g h ∂(P.gauss.stateDist j).prod (P.coins j) = ∫⁻ u, ∫⁻ y, ∫⁻ ys, ∫⁻ ω, g ((u, y), (ys, ω)) ∂ν j
        ∂(Measure.pi fun _ => P.gauss.pieceDist j) ∂P.gauss.pieceDist j ∂P.gauss.keyDist j := fun {g} hg => by
    rw [(hν j).2, lintegral_prod _ hg.aemeasurable, Gauss.Model.stateDist,
      lintegral_prod _ hg.lintegral_prod_right'.aemeasurable]
    exact lintegral_congr fun u => lintegral_congr fun y =>
      lintegral_prod _ (hg.comp measurable_prodMk_left).aemeasurable
  rw [lintegral_map hf (measurable_swap k), e hf, e (g := fun h => f (swap k h)) (hf.comp (measurable_swap k))]
  refine lintegral_congr fun u => ?_
  have h1 : Measurable fun p : (Vec R n × (Fin M → Vec R n)) × Ω => f ((u, p.1.1), (p.1.2, p.2)) :=
    hf.comp ((measurable_const.prodMk measurable_fst.fst).prodMk (measurable_fst.snd.prodMk measurable_snd))
  exact lintegral_exchange (P.gauss.pieceDist j) k (f := fun p => ∫⁻ ω, f ((u, p.1), (p.2, ω)) ∂ν j)
    h1.lintegral_prod_right'

theorem measurable_chance [Countable Msg] (use : Fin T → Fin J → Fin M) (h : P.Ok) (j : Fin T) (tr : List Msg) (k : Fin J) :
    Measurable fun p : D × (Fin T → Hold R n ((Fin M → Vec R n) × Ω)) × State R n =>
      chance use P j p.1 p.2.1 tr k p.2.2 := by
  have := h.1.2.1 j
  have h1 : Measurable fun q : (D × (Fin T → Hold R n ((Fin M → Vec R n) × Ω)) × State R n) × ((Fin M → Vec R n) × Ω) =>
      update q.1.2.1 j (swap (use j k) (q.1.2.2, q.2)) :=
    measurable_update'.comp (measurable_fst.snd.fst.prodMk
      ((measurable_swap (use j k)).comp (measurable_fst.snd.snd.prodMk measurable_snd)))
  exact measurable_measure_prodMk_left (ν := P.coins j)
    ((measurable_fst.fst.prodMk h1) (Plain.measurableSet_passes h tr k))

theorem pass_at [Countable Msg] (use : Fin T → Fin J → Fin M) (hP : P.Ok) (hp : Pieces P) (h : P.gauss.PiecesOk) {τ K κ η : ℝ} {w : Fin R → ℝ}
    (hτ : 0 < τ) (hc : P.ChallengesOk τ) (hw : Weights n τ w) (hs : ∀ j r, 0 < w r → P.spread j r ≠ 0) (hK : 0 < K)
    (hκ : 0 < κ) (hκ2 : κ ≤ 2) (hη : 0 < η)
    {G : Fin T → List Msg → Fin J → D × (Fin T → Hold R n ((Fin M → Vec R n) × Ω)) × Vec R n → ℝ}
    (hG : ∀ j v k, Measurable (G j v k)) (d : D) :
    P.play {x | ∃ tr k, P.Passes d x tr k} ≤ J * ∏ j, ENNReal.ofReal ((1 + η) * P.gauss.kept j τ K κ w) +
      ∑ j, ENNReal.ofReal ((1 + 1 / η) * (1 + √(rarity K)) ^ 2) * P.errorAt j (chance use P j) (G j) d := by
  choose a A hA hE using fun k tr => Plain.exists_sides hP d tr k
  have hco := hP.1.2.1
  let σ : Fin J → (Fin T → Hold R n ((Fin M → Vec R n) × Ω)) → Fin T → Hold R n ((Fin M → Vec R n) × Ω) :=
    fun k x i => swap (use i k) (x i)
  have hσ : ∀ k, MeasurePreserving (σ k) P.play P.play := fun k =>
    measurePreserving_pi _ _ fun i => preserving_swap hp (use i k) i
  have hσ2 : ∀ k x, σ k (σ k x) = x := fun k x => funext fun i => swap_swap (use i k) (x i)
  have hu : ∀ k x j y, σ k (update x j y) = update (σ k x) j (swap (use j k) y) := fun k x j y =>
    funext fun i => apply_update (fun i => swap (use i k)) x j y i
  have one := fun k => Setting.family_le hP.1 (P.chal d k) h hτ (hc d k).1 (hc d k).2 hw hs hK hκ hκ2 hη
    (fun tr x => P.Passes d (σ k x) tr k) (fun _ _ _ h1 h2 => (h1.unique h2).1) (a k)
    (fun tr i => swap (use i k) ⁻¹' A k tr i) (fun tr i => measurable_swap (use i k) (hA k tr i)) (fun tr x => hE k tr (σ k x))
    (G := fun j v p => G j v k (d, σ k p.1, p.2)) fun j v =>
      (hG j v k).comp (measurable_const.prodMk (((hσ k).measurable.comp measurable_fst).prodMk measurable_snd))
  have e : {x | ∃ tr k, P.Passes d x tr k} = ⋃ k, ⋃ tr, {x | P.Passes d x tr k} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]; exact exists_comm
  have e1 : ∀ k tr, P.play {x | P.Passes d x tr k} = P.play {x | P.Passes d (σ k x) tr k} := fun k tr =>
    ((hσ k).measure_preimage
      (measurable_prodMk_left (Plain.measurableSet_passes hP tr k)).nullMeasurableSet).symm
  have e2 : ∀ k (f : (Fin T → Hold R n ((Fin M → Vec R n) × Ω)) → ℝ≥0∞),
      ∫⁻ x, f (σ k x) ∂P.play ≤ ∫⁻ x, f x ∂P.play := fun k f => by
    have := lintegral_map_le (μ := P.play) (fun x => f (σ k x)) (hσ k).aemeasurable
    simpa only [(hσ k).map_eq, hσ2] using this
  rw [e]
  refine ((measure_iUnion_fintype_le _ _).trans (sum_le_sum fun k _ => (measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum fun tr => (e1 k tr).le).trans (one k)))).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_comm]
  refine add_le_add_right (sum_le_sum fun j _ => ?_) _
  simp_rw [ENNReal.tsum_mul_left, hu]
  rw [← mul_sum, ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine mul_le_mul_right ((ENNReal.tsum_le_tsum fun v => (sum_le_sum fun k _ => e2 k fun x => ∫⁻ u, ∫⁻ z,
    ENNReal.ofReal (hell (P.density j (P.chal d k) (chance use P j d x v k) u z) (G j v k (d, x, z)))
      ∂volume ∂P.gauss.keyDist j).trans ((sum_lintegral_le _ _ _).trans
    (lintegral_mono fun x => sum_lintegral_le _ _ _))).trans ((tsum_lintegral_le _ _).trans
      (lintegral_mono fun x => tsum_lintegral_le _ _))) _

theorem lowerBound_holds : LowerBound := by
  intro T R n J M D Ω Msg _ _ _ P use τ ε b₀ K κ w hP hp h hτ hc hw hW hε hk hK hTx hκ0 hκ2 hκb
  set x := gain ε K with hxd
  have hx0 : 0 < x := mul_pos (sqrt_pos.2 hε) (by positivity)
  have hT1 : 0 < 1 - T * x := sub_pos.2 hTx
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp [Plain.pass]
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have h1 : P.pass ≤ 1 := Plain.pass_le_one hP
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
  have := hP.1.1
  have := Setting.prob_play hP.1
  have main := mean_le P.data (univ : Finset (Fin T)) (p := fun d => P.play {x | ∃ tr k, P.Passes d x tr k})
    (fun d => prob_le_one) (err := fun j => P.errorAt j (chance use P j) (G j))
    (fun j _ => Setting.measurable_errorAt hP.1 j (measurable_chance use hP j) (hG j))
    (b := J * (exp (-κ) / (1 - x)) ^ T) (lam := lam) (by positivity) (by positivity) hε.le
    (by rwa [hl', card_univ, Fintype.card_fin]) (fun d => ?_) fun j _ => herr j
  · rw [hl', card_univ, Fintype.card_fin, mul_div_assoc] at main
    exact main
  refine (pass_at use hP hp h hτ hc hw (Gauss.Model.spread_ne hb hW) hK hκ hκ2 hη hG d).trans (add_le_add_left ?_ _)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg J), ENNReal.ofReal_natCast]
  exact mul_le_mul_right hρ _

theorem needs {T N : ℕ} {s κ : ℝ} (hT : T * (0.009338 : ℝ) < 1) (hs : s ^ 2 ≤ 0.96465 * T) (h0 : 0 ≤ κ) (h2 : κ ≤ 2)
    (hκ : κ ≤ level 8 * s * 0.020277) (hN : 0 < N)
    (hc : (N : ℝ) ≤ ((∑ i ∈ range 9, κ ^ i / i.factorial) * (1 - 0.009338)) ^ T * (1 - T * 0.009338)) : Needs T N := by
  intro J M D Ω Msg _ _ _ P use hP hp h hk
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hT' : (T : ℝ) * gain (1 / 2 ^ 64) 8 ≤ T * 0.009338 :=
    mul_le_mul_of_nonneg_left Gauss.gain_eight (Nat.cast_nonneg _)
  refine (lowerBound_holds T 11 256 J M D Ω Msg P use 49 (1 / 2 ^ 64) 0.020277 8 κ Gauss.weight65 hP hp h.1 (by norm_num)
    h.challengesOk Gauss.weights65 h.wide (by norm_num) hk (by norm_num) (hT'.trans_lt hT) h0 h2
    (kappa_le (s := s) (Nat.cast_nonneg _) hs hκ)).trans ?_
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (bound_le_count (Nat.cast_nonneg _) h0 hN' hT hc)
    (Nat.cast_nonneg J))).trans (le_of_eq ?_)
  rw [mul_one_div, ENNReal.ofReal_div_of_pos hN', ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

theorem attemptsMldsa65_holds : AttemptsMldsa65 := by
  refine ⟨needs (s := 2.94649) (κ := 0.4852) ?_ ?_ ?_ ?_ ?_ ?_ ?_, needs (s := 3.5412) (κ := 0.5831) ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    needs (s := 4.04957) (κ := 0.66685) ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
  norm_num [sum_range_succ, Nat.factorial, level]

end LowerBounds.Reject.Talk.Block
