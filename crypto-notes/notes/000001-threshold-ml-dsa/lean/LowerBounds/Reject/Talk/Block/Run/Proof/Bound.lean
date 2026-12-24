import LowerBounds.Reject.Talk.Block.Run.Statement
import LowerBounds.Reject.Talk.Block.Proof.Bound
/-! # The bound for a run

Only the first `m` attempts pay the product of the shares kept, and the errors are summed once. -/
noncomputable section
namespace LowerBounds.Reject.Talk.Block.Run
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State hell Weights level gain discount rarity)
open scoped ENNReal NNReal

variable {T R n J M : ℕ} {D Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω]
  {P : Plain T R n J D ((Fin M → Vec R n) × Ω) Msg}

theorem within_at [Countable Msg] (use : Fin T → Fin J → Fin M) (hP : P.Ok) (hp : Pieces P) (h : P.gauss.PiecesOk) {τ K κ η : ℝ} {w : Fin R → ℝ}
    (hτ : 0 < τ) (hc : P.ChallengesOk τ) (hw : Weights n τ w) (hs : ∀ j r, 0 < w r → P.spread j r ≠ 0) (hK : 0 < K)
    (hκ : 0 < κ) (hκ2 : κ ≤ 2) (hη : 0 < η)
    {G : Fin T → List Msg → Fin J → D × (Fin T → Hold R n ((Fin M → Vec R n) × Ω)) × Vec R n → ℝ}
    (hG : ∀ j v k, Measurable (G j v k)) (m : ℕ) (d : D) :
    P.play {x | ∃ tr k, k.val < m ∧ P.Passes d x tr k} ≤ m * ∏ j, ENNReal.ofReal ((1 + η) * P.gauss.kept j τ K κ w) +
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
  have e : {x | ∃ tr k, k.val < m ∧ P.Passes d x tr k} =
      ⋃ k ∈ ({k | k.val < m} : Finset (Fin J)), ⋃ tr, {x | P.Passes d x tr k} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_filter, mem_univ, true_and, exists_prop]
    exact ⟨fun ⟨tr, k, h1, h2⟩ => ⟨k, h1, tr, h2⟩, fun ⟨k, h1, tr, h2⟩ => ⟨tr, k, h1, h2⟩⟩
  have hcard : #({k | k.val < m} : Finset (Fin J)) ≤ m := by
    simpa using card_le_card_of_injOn (s := ({k | k.val < m} : Finset (Fin J))) (t := range m) Fin.val
      (fun k hk => by simpa using hk) Fin.val_injective.injOn
  have e1 : ∀ k tr, P.play {x | P.Passes d x tr k} = P.play {x | P.Passes d (σ k x) tr k} := fun k tr =>
    ((hσ k).measure_preimage
      (measurable_prodMk_left (Plain.measurableSet_passes hP tr k)).nullMeasurableSet).symm
  have e2 : ∀ k (f : (Fin T → Hold R n ((Fin M → Vec R n) × Ω)) → ℝ≥0∞),
      ∫⁻ x, f (σ k x) ∂P.play ≤ ∫⁻ x, f x ∂P.play := fun k f => by
    have := lintegral_map_le (μ := P.play) (fun x => f (σ k x)) (hσ k).aemeasurable
    simpa only [(hσ k).map_eq, hσ2] using this
  rw [e]
  refine ((measure_biUnion_finset_le _ _).trans (sum_le_sum fun k _ => (measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum fun tr => (e1 k tr).le).trans (one k)))).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  refine add_le_add (mul_le_mul_left (by exact_mod_cast hcard) _)
    ((sum_le_sum_of_subset (subset_univ _)).trans (sum_comm.trans_le (sum_le_sum fun j _ => ?_)))
  simp_rw [ENNReal.tsum_mul_left, hu]
  rw [← mul_sum, ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine mul_le_mul_right ((ENNReal.tsum_le_tsum fun v => (sum_le_sum fun k _ => e2 k fun x => ∫⁻ u, ∫⁻ z,
    ENNReal.ofReal (hell (P.density j (P.chal d k) (chance use P j d x v k) u z) (G j v k (d, x, z)))
      ∂volume ∂P.gauss.keyDist j).trans ((sum_lintegral_le _ _ _).trans
    (lintegral_mono fun x => sum_lintegral_le _ _ _))).trans ((tsum_lintegral_le _ _).trans
      (lintegral_mono fun x => tsum_lintegral_le _ _))) _

theorem within_holds : Within := by
  intro T R n J M D Ω Msg _ _ _ P use τ ε b₀ K κ w hP hp h hτ hc hw hW hε hk hK hTx hκ0 hκ2 hκb m
  set x := gain ε K with hxd
  have hx0 : 0 < x := mul_pos (sqrt_pos.2 hε) (by positivity)
  have := hP.1.1
  have := Setting.prob_play hP.1
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [within]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : within P m ≤ 1 := (lintegral_mono fun d => prob_le_one).trans (by simp)
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact h1.trans (ENNReal.one_le_ofReal.2 (by simpa using hm1))
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hx1 : 0 < 1 - x := by nlinarith
  rcases hκ0.eq_or_lt with rfl | hκ
  · refine h1.trans (ENNReal.one_le_ofReal.2 (le_add_of_le_of_nonneg (one_le_mul_of_one_le_of_one_le hm1 ?_)
      (by positivity)))
    rw [neg_zero, exp_zero]
    exact one_le_pow₀ ((one_le_div hx1).2 (by linarith))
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
  have me := fun j => Setting.measurable_errorAt hP.1 j (measurable_chance use hP j) (hG j)
  refine (lintegral_mono (within_at use hP hp h hτ hc hw (Gauss.Model.spread_ne hb hW) hK hκ hκ2 hη hG m)).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_finsetSum _ fun j _ => (me j).const_mul _, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]
  refine add_le_add (mul_le_mul_right hρ _) ((sum_le_sum (g := fun _ => ENNReal.ofReal x) fun j _ => ?_).trans ?_)
  · rw [lintegral_const_mul _ (me j)]
    exact (mul_le_mul_right ((herr j).trans (mul_one _).le) _).trans
      ((ENNReal.ofReal_mul (by positivity)).symm.trans (congrArg _ hl')).le
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg T),
      ENNReal.ofReal_natCast]

/-- If the chance of a pass within `m` attempts grows at most as `m A + y`, the mean length is at least `(1 - y)² / (2 A)`. -/
theorem le_length {Ω : Type} [MeasurableSpace Ω] {P : Plain T R n J D Ω Msg} {A y : ℝ} (hA : 0 < A) (hy0 : 0 ≤ y)
    (hy : y < 1) (hJ : 1 - y ≤ J * A) (h : ∀ m : ℕ, within P m ≤ ENNReal.ofReal (m * A + y)) :
    ENNReal.ofReal ((1 - y) ^ 2 / (2 * A)) ≤ length P := by
  have hy1 : 0 < 1 - y := sub_pos.2 hy
  set N := ⌈(1 - y) / A⌉₊ with hN
  have hNJ : N ≤ J := Nat.ceil_le.2 ((div_le_iff₀ hA).2 hJ)
  have h1 : 1 - y ≤ N * A := (div_le_iff₀ hA).1 (Nat.le_ceil _)
  have h2 : (N - 1 : ℝ) * A ≤ 1 - y :=
    (le_div_iff₀ hA).1 (by linarith [Nat.ceil_lt_add_one (show 0 ≤ (1 - y) / A by positivity)])
  have h3 : ∀ k : ℕ, ∑ m ∈ range k, (1 - (m * A + y)) = k * (1 - y) - k * (k - 1) * A / 2 := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
  have h4 : ∀ m ∈ range N, 0 ≤ 1 - (m * A + y) := fun m hm => by
    have : (m : ℝ) ≤ N - 1 := by
      have : m + 1 ≤ N := mem_range.1 hm
      have : (m : ℝ) + 1 ≤ N := by exact_mod_cast this
      linarith
    nlinarith
  calc _ ≤ ENNReal.ofReal (∑ m ∈ range N, (1 - (m * A + y))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        rw [h3, div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hN0 hA.le), mul_le_mul_of_nonneg_left h1 hy1.le]
    _ = ∑ m ∈ range N, ENNReal.ofReal (1 - (m * A + y)) := ENNReal.ofReal_sum_of_nonneg h4
    _ ≤ ∑ m ∈ range N, (1 - within P m) := sum_le_sum fun m _ => by
        rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]; exact tsub_le_tsub_left (h m) _
    _ ≤ _ := sum_le_sum_of_subset (range_subset_range.2 hNJ)

theorem meanLength_holds : MeanLength := by
  intro T R n J M D Ω Msg _ _ _ P use τ ε b₀ K κ B w hP hp h hτ hc hw hW hε hk hK hTx hκ0 hκ2 hκb hB hJ
  have main := within_holds T R n J M D Ω Msg P use τ ε b₀ K κ w hP hp h hτ hc hw hW hε hk hK hTx hκ0 hκ2 hκb
  have h1 : 0 < 1 - T * gain ε K := sub_pos.2 hTx
  have hB0 : 0 < B := by
    by_contra hb
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) J) (neg_nonneg.2 (not_lt.1 hb))]
  have hA : (exp (-κ) / (1 - gain ε K)) ^ T = B * (1 - T * gain ε K) := by rw [hB, div_mul_cancel₀ _ h1.ne']
  rw [hA] at main
  refine le_trans (le_of_eq ?_) (le_length (by positivity) (mul_nonneg (Nat.cast_nonneg T) (Gauss.gain_nonneg ε K)) hTx
    (by nlinarith) main)
  congr 1; field_simp

theorem gain_run : gain (1 / 2 ^ 64) 7.9 ≤ 0.00625 := by
  refine (Gauss.gain_le (E := 2.7182818286 ^ 31 * 1.22753) (S := 26785000) (by norm_num) ?_ (by norm_num)
    (by norm_num)).trans (by norm_num)
  have h1 := Gauss.exp_nat_le 31
  have h2 : exp (0.205 : ℝ) ≤ 1.22753 := by
    have := Real.exp_bound' (x := 0.205) (by norm_num) (by norm_num) (n := 6) (by norm_num)
    refine this.trans ?_
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num
  rw [show (7.9 : ℝ) ^ 2 / 2 = (31 : ℕ) + 0.205 by norm_num, exp_add]
  gcongr

theorem attempts17_holds : Attempts17 := by
  intro J M D Ω Msg _ _ _ P use hP hp h hk hJ
  have hx := gain_run
  have hL := Gauss.level_pos (K := 7.9) (by norm_num)
  have hs : (4.04957 : ℝ) ≤ √(discount (256 : ℕ) 49 Gauss.weight65 * (17 : ℕ)) :=
    le_sqrt_of_sq_le (le_trans (by norm_num) (mul_le_mul_of_nonneg_right Gauss.discount65 (Nat.cast_nonneg 17)))
  have main := within_holds 17 11 256 J M D Ω Msg P use 49 (1 / 2 ^ 64) 0.020277 7.9 0.65876 Gauss.weight65 hP hp h.1
    (by norm_num) h.challengesOk Gauss.weights65 h.wide (by norm_num) hk (by norm_num) (by push_cast; linarith)
    (by norm_num) (by norm_num) (le_trans (b := level 7.9 * 4.04957 * 0.020277) (by unfold level; norm_num) (by gcongr))
  have hA : (exp (-0.65876) / (1 - gain (1 / 2 ^ 64) 7.9)) ^ 17 ≤ 1 / 65400 := by
    have h1 : 0 < 1 - gain (1 / 2 ^ 64) 7.9 := by linarith
    rw [exp_neg, ← one_div, div_div, div_pow, one_pow]
    refine one_div_le_one_div_of_le (by norm_num) (le_trans
      (b := ((∑ i ∈ range 9, (0.65876 : ℝ) ^ i / i.factorial) * (1 - 0.00625)) ^ 17) ?_ ?_)
    · norm_num [sum_range_succ, Nat.factorial]
    · gcongr
      exact Real.sum_le_exp_of_nonneg (by norm_num) 9
  have hJ' : (60000 : ℝ) ≤ J := by exact_mod_cast hJ
  refine le_trans ?_ (le_length (A := 1 / 65400) (y := 17 * 0.00625) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) fun m => (main m).trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  · push_cast; gcongr

end LowerBounds.Reject.Talk.Block.Run
