import LowerBounds.Reject.Talk.Block.Witness.Many
/-! # A run that mostly passes

The block with offers releases the first attempt that all parties offer. Its mean length is under 1,950,000 for every
`J` up to `10^15`, so for large `J` it fails with chance at most `1,950,000 / J`. -/
noncomputable section
namespace LowerBounds.Reject.Talk.Block
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State negacyclic width65)
open scoped ENNReal NNReal

variable {T R n J : ℕ} {D Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω]

theorem play_within [Countable Msg] {P : Plain T R n J D Ω Msg} (hP : P.Ok) (d : D) (m : ℕ) :
    P.play {x | ∃ tr k, k.val < m ∧ P.Passes d x tr k} = ∑' tr, ∑ k : Fin J, P.play {x | k.val < m ∧ P.Passes d x tr k} := by
  have e : {x | ∃ tr k, k.val < m ∧ P.Passes d x tr k} =
      ⋃ p : List Msg × Fin J, {x | p.2.val < m ∧ P.Passes d x p.1 p.2} := by ext x; simp
  have hm : ∀ p : List Msg × Fin J, MeasurableSet {x | p.2.val < m ∧ P.Passes d x p.1 p.2} := fun p =>
    (MeasurableSet.const _).inter (measurable_prodMk_left (Plain.measurableSet_passes hP p.1 p.2))
  have hd : Pairwise (Disjoint on fun p : List Msg × Fin J => {x | p.2.val < m ∧ P.Passes d x p.1 p.2}) := fun p p' h =>
    Set.disjoint_left.2 fun x h1 h2 => h (Prod.ext (Plain.Passes.unique h1.2 h2.2).1 (Plain.Passes.unique h1.2 h2.2).2)
  rw [e, measure_iUnion hd hm, ENNReal.tsum_prod']
  simp only [tsum_fintype]

theorem le_within_offers {S : Setting T R n J D Ω} {g : ℝ} (hS : S.Ok) (h : S.gauss.PiecesOk) (hg : 0 ≤ g) (hg1 : g < 1)
    {a : ℝ} (ha : 0 ≤ a)
    (hK : ∀ j d k, ENNReal.ofReal a ≤ ∫⁻ s, ENNReal.ofReal (cut S g j d k s) ∂S.gauss.stateDist j) (m : ℕ) :
    ENNReal.ofReal ((∑ k : Fin J, if k.val < m then (1 - g ^ T) ^ k.val else 0) * a ^ T) ≤ Run.within (offers S g) m := by
  have hd : IsProbabilityMeasure (offers S g).data := hS.1
  have := (ok_offers (g := g) hS).1.2.1
  refine le_trans (by simp) (lintegral_mono (f := fun _ =>
    ENNReal.ofReal ((∑ k : Fin J, if k.val < m then (1 - g ^ T) ^ k.val else 0) * a ^ T)) fun d => ?_)
  have hw : ∀ (k : Fin J) (b : Fin T → Fin J → Bool),
      0 ≤ (if k.val < m ∧ first b = some k then ∏ i, weight g k (b i) else 0) * a ^ T :=
    fun k b => mul_nonneg (by split_ifs; exacts [prod_nonneg fun i _ => weight_nonneg k hg hg1 _, le_rfl]) (by positivity)
  have inj : Injective (full (T := T) (J := J)) := fun b b' e => by rw [← entry_full b, e, entry_full]
  have e0 : ∀ k : Fin J, (if k.val < m then (1 - g ^ T) ^ k.val else 0) =
      ∑ b : Fin T → Fin J → Bool, if k.val < m ∧ first b = some k then ∏ i, weight g k (b i) else 0 := fun k => by
    by_cases hk : k.val < m
    · simp only [hk, true_and, if_true]; exact (sum_first g k).symm
    · simp only [hk, false_and, if_false, sum_const_zero]
  beta_reduce
  rw [play_within (ok_offers hS)]
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective inj _)
  simp only [e0, sum_mul]
  rw [tsum_fintype, sum_comm, ENNReal.ofReal_sum_of_nonneg fun b _ => sum_nonneg fun k _ => hw k b]
  refine sum_le_sum fun b _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hw k b]
  refine sum_le_sum fun k _ => ?_
  split_ifs with hb
  · have e : {x | k.val < m ∧ (offers S g).Passes d x (full b) k} = Set.univ.pi fun i => side S g i d k (b i) := by
      ext x
      simp only [Set.mem_ofPred_eq, passes_offers, hb.1, hb.2, congrFun (entry_full b), true_and, Set.mem_pi,
        Set.mem_univ, true_imp_iff]
    rw [e, Setting.play, Measure.pi_pi, ← Fin.prod_const, ← prod_mul_distrib,
      ENNReal.ofReal_prod_of_nonneg fun i _ => mul_nonneg (weight_nonneg k hg hg1 _) ha]
    refine prod_le_prod' fun i _ => le_of_le_of_eq ?_ (hold_side hS h hg hg1 i d k ((first_eq.1 hb.2).1 i)).symm
    rw [ENNReal.ofReal_mul (weight_nonneg k hg hg1 _)]
    exact mul_le_mul_right (hK i d k) _
  · simp

theorem length_le {P : Plain T R n J D Ω Msg} {q A δ : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) (hδ : 0 ≤ δ) (hA : (1 - δ) * q ≤ A)
    (h : ∀ m, ENNReal.ofReal ((∑ k : Fin J, if k.val < m then (1 - q) ^ k.val else 0) * A) ≤ Run.within P m) :
    Run.length P ≤ ENNReal.ofReal (J * δ + 1 / q) := by
  have hp : ∀ k : ℕ, 0 ≤ (1 - q) ^ k := fun k => pow_nonneg (by linarith) k
  have e : ∀ m ∈ range J, 1 - Run.within P m ≤ ENNReal.ofReal (δ + (1 - q) ^ m) := fun m hm => by
    have e1 : (∑ k : Fin J, if k.val < m then (1 - q) ^ k.val else 0) = ∑ k ∈ range m, (1 - q) ^ k := by
      rw [Fin.sum_univ_eq_sum_range (fun k => if k < m then (1 - q) ^ k else 0) J, ← sum_filter]
      congr 1; ext k; simp only [mem_filter, mem_range] at hm ⊢; omega
    have e2 := geom_sum_mul_neg (1 - q) m
    rw [sub_sub_cancel] at e2
    have hs : 0 ≤ ∑ k ∈ range m, (1 - q) ^ k := sum_nonneg fun k _ => hp k
    have e3 := mul_le_mul_of_nonneg_left hA hs
    rw [mul_left_comm, e2] at e3
    have hm1 : (1 - q) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    refine (tsub_le_tsub_left ((ENNReal.ofReal_le_ofReal (e1 ▸ e3)).trans (h m)) 1).trans ?_
    rw [tsub_le_iff_right, ← ENNReal.ofReal_one]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
    nlinarith [mul_nonneg hδ (hp m)]
  refine (sum_le_sum e).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun m _ => add_nonneg hδ (hp m)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e2 := geom_sum_mul_neg (1 - q) J
  rw [sub_sub_cancel] at e2
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  gcongr
  rw [le_div_iff₀ h0, e2]; linarith [hp J]

/-- At 17 parties, for every `J` from 60,000 to `10^15` and any distribution of ML-DSA-65 challenges, the run with offers
meets the premises of `Run.Attempts17`, and its mean length lies between 26,000 and 1,950,000. -/
theorem Run.witness_length (J : ℕ) (hJ0 : 60000 ≤ J) (hJ : J ≤ 10 ^ 15) {D : Type} [MeasurableSpace D] (data : Measure D)
    [IsProbabilityMeasure data] (c : D → Fin J → Fin 256 → ℤ) (hm : Measurable c) (hc : ∀ d k, IsChallenge (c d k)) :
    ∃ P : Plain 17 11 256 J D ((Fin J → Vec 11 256) × (Fin J → ℝ)) (Fin J → Bool),
      P.data = data ∧ (∀ d k, P.chal d k = negacyclic (c d k)) ∧ P.Ok ∧ Pieces P ∧ Mldsa65 P.toSetting ∧
      Run.KeyFree (fun _ l => l) P (1 / 2 ^ 64) ∧ 26000 ≤ Run.length P ∧ Run.length P ≤ ENNReal.ofReal 1950000 := by
  have hS : (many65 J data c).Ok := by
    refine ⟨‹_›, fun _ => inferInstanceAs (IsProbabilityMeasure uniform), fun k a b => ?_⟩
    have h : Measurable fun d => (c d k (a - b) : ℝ) := (measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp
      ((measurable_pi_apply _).comp ((measurable_pi_apply k).comp hm))
    simp only [many65, negacyclic]
    split_ifs
    exacts [h, h.neg]
  have h0 := mldsa65_setting65 (T := 17) (data := data) (c := fun _ k => if k.val < 49 then 1 else 0) (by norm_num)
    fun _ => isChallenge_ones
  have hp : (many65 J data c).gauss.PiecesOk := h0.1
  have hM : Mldsa65 (offers (many65 J data c) 0.4267).toSetting := ⟨h0.1, rfl, fun d k => ⟨c d k, hc d k, rfl⟩, h0.2.2.2⟩
  have hμ : ∀ j d k, ∫⁻ x, ENNReal.ofReal ((many65 J data c).gauss.ratio j ((many65 J data c).chal d k) x ^ (63 + 1))
      ∂(many65 J data c).gauss.stateDist j ≤ ENNReal.ofReal (4.243 ^ 5 * 7.828 ^ 6) := fun j d k =>
    Gauss.moment_equal (T := 17) (data := PMF.pure ()) (c := fun _ => c d k) (acc := fun _ _ => 0) (by norm_num)
      (fun _ => hc d k) 63 (y₁ := 0.5751) (y₂ := 0.4549) (X₁ := 4.243) (X₂ := 7.828) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) j ()
  have he := Gauss.error_le (a := 0.4267 ^ (63 + 1) * (4.243 ^ 5 * 7.828 ^ 6)) (ε := 1 / 2 ^ 64) (s := 63)
    (b := 0.4267 - 0.4267 ^ (63 + 1) * (4.243 ^ 5 * 7.828 ^ 6)) (by norm_num) (by norm_num) (by norm_num)
  have hk := keyFree_offers (g := 0.4267) hS hp (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hμ he
  have hl := le_within_offers (g := 0.4267) hS hp (by norm_num) (by norm_num) (by norm_num) fun j d k =>
    (cut_mean hp (by norm_num) (by norm_num) (by norm_num) (by norm_num) j d k (hμ j d k) he).1
  have hk' := Run.keyFree_of_block (ok_offers hS) hk
  have hJ' : (J : ℝ) ≤ 10 ^ 15 := by exact_mod_cast hJ
  refine ⟨offers (many65 J data c) 0.4267, rfl, fun _ _ => rfl, ok_offers hS, pieces_offers, hM, hk',
    Run.attempts17 J J D _ _ _ _ (ok_offers hS) pieces_offers hM hk' hJ0,
    (length_le (δ := 1 / 10 ^ 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl).trans
      (ENNReal.ofReal_le_ofReal ?_)⟩
  have : (1 : ℝ) / 0.4267 ^ 17 ≤ 1941000 := by norm_num
  linarith

end LowerBounds.Reject.Talk.Block
