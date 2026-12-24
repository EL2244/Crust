import LowerBounds.Reject.Talk.Block.Witness.Offers
import LowerBounds.Reject.Talk.Block.Run.Witness.Basic
/-! # The block with offers is key-free and gains nearly the factor `J`

Attempt `k` is the first that all parties offer with chance `(1 - g^T)^k g^T`, and the offers on other attempts do not read
the key parts. So the block has the error of one cut, and its chance of a pass is the sum of `(1 - g^T)^k` times that
of one cut. -/
noncomputable section
namespace LowerBounds.Reject.Talk.Block
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State negacyclic width65)
open scoped ENNReal NNReal

variable {T R n J : ℕ} {D Ω : Type} [MeasurableSpace D] [MeasurableSpace Ω] {S : Setting T R n J D Ω} {g : ℝ}

theorem sum_first (g : ℝ) (k : Fin J) :
    ∑ b : Fin T → Fin J → Bool, (if first b = some k then ∏ i, weight g k (b i) else 0) = (1 - g ^ T) ^ k.val := by
  let p : (Fin T → Bool) → ℝ := fun c => ∏ i, if c i then g else 1 - g
  let f : Fin J → (Fin T → Bool) → ℝ := fun l c =>
    if l = k then (if c = fun _ => true then 1 else 0) else if l < k ∧ c = fun _ => true then 0 else p c
  have hp : ∑ c, p c = 1 := by
    have := prod_univ_sum (fun _ : Fin T => (univ : Finset Bool)) fun _ a => if a then g else 1 - g
    rw [Fintype.piFinset_univ] at this
    exact this.symm.trans (by simp)
  have e : ∀ b : Fin T → Fin J → Bool, (if first b = some k then ∏ i, weight g k (b i) else 0) =
      ∏ l, f l fun i => b i l := fun b => by
    split_ifs with hb
    · obtain ⟨h1, h2⟩ := first_eq.1 hb
      rw [← prod_erase_mul _ _ (mem_univ k), show f k (fun i => b i k) = 1 by simp [f, h1], mul_one]
      simp only [weight]
      rw [prod_comm]
      refine prod_congr rfl fun l hl => ?_
      simp only [f, if_neg (ne_of_mem_erase hl)]
      rw [if_neg fun h => h2 l h.1 (funext_iff.1 h.2)]
    · rw [first_eq, not_and_or] at hb
      rcases hb with hb | hb
      · exact (prod_eq_zero (mem_univ k) (by simp only [f, if_true]; exact if_neg fun h => hb (funext_iff.1 h))).symm
      · obtain ⟨l, hl, h⟩ : ∃ l, l < k ∧ ∀ i, b i l = true := by simpa using hb
        exact (prod_eq_zero (mem_univ l) (by simp only [f, if_neg hl.ne]; exact if_pos ⟨hl, funext h⟩)).symm
  have hf : ∀ l, ∑ c, f l c = if l < k then 1 - g ^ T else 1 := fun l => by
    by_cases h1 : l = k
    · simp [f, h1]
    by_cases h2 : l < k
    · have : ∀ c, f l c = p c - if c = fun _ => true then g ^ T else 0 := fun c => by
        simp only [f, if_neg h1, h2, true_and]
        split_ifs with hc
        · simp [p, hc]
        · simp
      simp only [this, sum_sub_distrib, hp, sum_ite_eq', mem_univ, if_true, if_pos h2]
    · simp only [f, if_neg h1, h2, false_and, if_false, hp]
  simp_rw [e]
  have := prod_univ_sum (fun _ : Fin J => (univ : Finset (Fin T → Bool))) f
  rw [Fintype.piFinset_univ] at this
  refine (Fintype.sum_equiv (Equiv.piComm fun _ _ => Bool) _ (fun c : Fin J → Fin T → Bool => ∏ l, f l (c l))
    fun _ => rfl).trans (this.symm.trans ?_)
  simp only [hf]
  rw [prod_ite, prod_const, prod_const_one, mul_one, show ({l | l < k} : Finset (Fin J)) = Iio k by ext; simp,
    Fin.card_Iio]

open Classical in
/-- The factor of party `j`'s chance that does not read its released state. -/
def factor (S : Setting T R n J D Ω) (g : ℝ) (j : Fin T) (tr : List (Fin J → Bool)) (k : Fin J)
    (p : D × (Fin T → Hold R n ((Fin J → Vec R n) × (Fin J → ℝ)))) : ℝ :=
  if (tr = full (fun i : Fin T => entry tr i) ∧ first (fun i : Fin T => entry tr i) = some k) ∧
    ∀ i, i ≠ j → p.2 i ∈ side S g i p.1 k (entry tr i) then weight g k (entry tr j) else 0

theorem measurable_factor (hS : S.Ok) (j : Fin T) (tr : List (Fin J → Bool)) (k : Fin J) :
    Measurable (factor S g j tr k) := by
  refine Measurable.ite ((MeasurableSet.const _).inter ?_) measurable_const measurable_const
  have h : MeasurableSet {p : D × (Fin T → Hold R n ((Fin J → Vec R n) × (Fin J → ℝ))) |
      ∀ i, i ≠ j → p.2 i ∈ side S g i p.1 k (entry tr i)} := by
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
    have hm : Measurable fun p : D × (Fin T → Hold R n ((Fin J → Vec R n) × (Fin J → ℝ))) => (p.1, p.2 i) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    exact hm (measurableSet_side i k hS _)
  exact h

theorem chance_offers (hS : S.Ok) (h : S.gauss.PiecesOk) (hg : 0 ≤ g) (hg1 : g < 1) (j : Fin T) (d : D)
    (x : Fin T → Hold R n ((Fin J → Vec R n) × (Fin J → ℝ))) (tr : List (Fin J → Bool)) (k : Fin J) (s : State R n) :
    chance (fun _ l => l) (offers S g) j d x tr k s = ENNReal.ofReal (factor S g j tr k (d, x) * cut S g j d k s) := by
  have e : ∀ a, (∀ i, update x j a i ∈ side S g i d k (entry tr i)) ↔
      (∀ i, i ≠ j → x i ∈ side S g i d k (entry tr i)) ∧ a ∈ side S g j d k (entry tr j) := fun a =>
    ⟨fun h => ⟨fun i hi => by have := h i; rwa [update_of_ne hi] at this, by simpa only [update_self] using h j⟩,
      fun h i => by
        by_cases hi : i = j
        · subst hi; simpa only [update_self] using h.2
        · rw [update_of_ne hi]; exact h.1 i hi⟩
  change bag S j _ = _
  simp only [passes_offers, e, factor, ← and_assoc]
  split_ifs with hc
  · simp only [eq_true hc, true_and]
    exact bag_side j d k hS h hg hg1 ((first_eq.1 hc.1.2).1 j) s
  · simp [eq_false hc]

theorem hold_side (hS : S.Ok) (h : S.gauss.PiecesOk) (hg : 0 ≤ g) (hg1 : g < 1) (j : Fin T) (d : D) (k : Fin J)
    {b : Fin J → Bool} (hb : b k = true) : (S.gauss.stateDist j).prod (bag S j) (side S g j d k b) =
      ENNReal.ofReal (weight g k b) * ∫⁻ s, ENNReal.ofReal (cut S g j d k s) ∂S.gauss.stateDist j := by
  have hm : MeasurableSet (side S g j d k b) := measurable_prodMk_left (measurableSet_side j k hS b)
  have := (ok_offers (g := g) hS).1.2.1
  refine ((preserving_swap (P := offers S g) pieces_offers k j).measure_preimage hm.nullMeasurableSet).symm.trans
    ((Measure.prod_apply (measurable_swap k hm)).trans ?_)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun s => (bag_side j d k hS h hg hg1 hb s).trans (ENNReal.ofReal_mul (weight_nonneg k hg hg1 b))

theorem le_pass_offers (hS : S.Ok) (h : S.gauss.PiecesOk) (hg : 0 ≤ g) (hg1 : g < 1) {a : ℝ} (ha : 0 ≤ a)
    (hK : ∀ j d k, ENNReal.ofReal a ≤ ∫⁻ s, ENNReal.ofReal (cut S g j d k s) ∂S.gauss.stateDist j) :
    ENNReal.ofReal ((∑ k ∈ range J, (1 - g ^ T) ^ k) * a ^ T) ≤ (offers S g).pass := by
  have hd : IsProbabilityMeasure (offers S g).data := hS.1
  have := (ok_offers (g := g) hS).1.2.1
  refine le_trans (by simp) (lintegral_mono (f := fun _ => ENNReal.ofReal ((∑ k ∈ range J, (1 - g ^ T) ^ k) * a ^ T))
    fun d => ?_)
  have hw : ∀ (k : Fin J) (b : Fin T → Fin J → Bool), 0 ≤ (if first b = some k then ∏ i, weight g k (b i) else 0) * a ^ T :=
    fun k b => mul_nonneg (by split_ifs; exacts [prod_nonneg fun i _ => weight_nonneg k hg hg1 _, le_rfl]) (by positivity)
  have inj : Injective (full (T := T) (J := J)) := fun b b' e => by rw [← entry_full b, e, entry_full]
  beta_reduce
  rw [play_pass (ok_offers hS), ← Fin.sum_univ_eq_sum_range (fun k => (1 - g ^ T) ^ k) J]
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective inj _)
  simp only [← sum_first (T := T) g, sum_mul]
  rw [tsum_fintype, sum_comm, ENNReal.ofReal_sum_of_nonneg fun b _ => sum_nonneg fun k _ => hw k b]
  refine sum_le_sum fun b _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hw k b]
  refine sum_le_sum fun k _ => ?_
  split_ifs with hb
  · have e : {x | (offers S g).Passes d x (full b) k} = Set.univ.pi fun i => side S g i d k (b i) := by
      ext x
      simp only [Set.mem_ofPred_eq, passes_offers, hb, congrFun (entry_full b), true_and, Set.mem_pi,
        Set.mem_univ, true_imp_iff]
    rw [e, Setting.play, Measure.pi_pi, ← Fin.prod_const, ← prod_mul_distrib,
      ENNReal.ofReal_prod_of_nonneg fun i _ => mul_nonneg (weight_nonneg k hg hg1 _) ha]
    refine prod_le_prod' fun i _ => le_of_le_of_eq ?_ (hold_side hS h hg hg1 i d k ((first_eq.1 hb).1 i)).symm
    rw [ENNReal.ofReal_mul (weight_nonneg k hg hg1 _)]
    exact mul_le_mul_right (hK i d k) _
  · simp

theorem keyFree_offers (hS : S.Ok) (h : S.gauss.PiecesOk) {μ ε : ℝ} {s : ℕ} (hg : 0 ≤ g) (hg1 : g < 1) (hs : 0 < s)
    (hε : 0 ≤ ε) (hμ0 : 0 ≤ μ)
    (hμ : ∀ j d k, ∫⁻ x, ENNReal.ofReal (S.gauss.ratio j (S.chal d k) x ^ (s + 1)) ∂S.gauss.stateDist j ≤ ENNReal.ofReal μ)
    (he : g ^ (s + 1) * μ / (exp 1 * s) ^ 2 ≤ ε * (g - g ^ (s + 1) * μ)) : KeyFree (fun _ l => l) (offers S g) ε :=
  keyFree_of_factor (ok_offers hS) pieces_offers h hg hs hε hμ0 hμ he (factor S g) (measurable_factor hS)
    (fun j tr k p => by unfold factor; split_ifs; exacts [weight_nonneg k hg hg1 _, le_rfl]) (chance_offers hS h hg hg1)

theorem le_geom_sum {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) (J : ℕ) : J / (1 + J * q) ≤ ∑ k ∈ range J, (1 - q) ^ k := by
  have e := geom_sum_mul_neg (1 - q) J
  have h2 : (1 - q) ^ J * (1 + J * q) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith) J) (pow_nonneg (by linarith) J)).trans ?_
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  rw [sub_sub_cancel] at e
  rw [div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ h0
  rw [mul_right_comm, e]; linarith

/-- Seventeen parties with equal pieces, hard key parts and one challenge for each of `J` attempts. -/
def many65 (J : ℕ) (data : Measure D) (c : D → Fin J → Fin 256 → ℤ) : Setting 17 11 256 J D ℝ where
  data := data
  chal d k := negacyclic (c d k)
  width := width65
  share _ _ := 1 / (17 : ℕ)
  spread _ r := if r.val < 5 then 6.3 else 1.41
  coins _ := uniform

/-- At 17 parties, for any number `J` of attempts and any distribution of `J` ML-DSA-65 challenges, the block with offers
meets the premises of the counts. It passes with chance at least `J / (1,950,000 + 1.02 J)` and at most `J / 60,000`. -/
theorem witness_many (J : ℕ) {D : Type} [MeasurableSpace D] (data : Measure D) [IsProbabilityMeasure data]
    (c : D → Fin J → Fin 256 → ℤ) (hm : Measurable c) (hc : ∀ d k, IsChallenge (c d k)) :
    ∃ P : Plain 17 11 256 J D ((Fin J → Vec 11 256) × (Fin J → ℝ)) (Fin J → Bool), P.data = data ∧
      (∀ d k, P.chal d k = negacyclic (c d k)) ∧ P.Ok ∧ Pieces P ∧ Mldsa65 P.toSetting ∧
      KeyFree (fun _ l => l) P (1 / 2 ^ 64) ∧ ENNReal.ofReal (J / (1950000 + 1.02 * J)) ≤ P.pass ∧
      P.pass ≤ J / (60000 : ℕ) := by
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
  have hl := le_pass_offers (g := 0.4267) hS hp (by norm_num) (by norm_num) (by norm_num) fun j d k =>
    (cut_mean hp (by norm_num) (by norm_num) (by norm_num) (by norm_num) j d k (hμ j d k) he).1
  refine ⟨offers (many65 J data c) 0.4267, rfl, fun _ _ => rfl, ok_offers hS, pieces_offers, hM, hk,
    le_trans (ENNReal.ofReal_le_ofReal ?_) hl,
    attemptsMldsa65.2.2 J J D _ _ _ _ (ok_offers hS) pieces_offers hM hk⟩
  have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have h1 : (1 / 1950000 : ℝ) ≤ (0.4267 - 0.4267 ^ (63 + 1) * (4.243 ^ 5 * 7.828 ^ 6)) ^ 17 := by norm_num
  have h2 : (0.4267 : ℝ) ^ 17 ≤ 0.00000052 := by norm_num
  refine le_trans ?_ (mul_le_mul (le_geom_sum (by norm_num) (by norm_num) J) h1 (by norm_num)
    (sum_nonneg fun k _ => pow_nonneg (by norm_num) k))
  rw [← div_eq_mul_one_div, div_div]
  exact div_le_div_of_nonneg_left hJ (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left h2 hJ])

/-- With up to 40,000 attempts the block passes with chance at least `J / 2,000,000`, so the factor `J` is attained up to
the gap between the cut and the bound. -/
theorem factor_attained (J : ℕ) (hJ : J ≤ 40000) {D : Type} [MeasurableSpace D] (data : Measure D)
    [IsProbabilityMeasure data] (c : D → Fin J → Fin 256 → ℤ) (hm : Measurable c) (hc : ∀ d k, IsChallenge (c d k)) :
    ∃ P : Plain 17 11 256 J D ((Fin J → Vec 11 256) × (Fin J → ℝ)) (Fin J → Bool), P.data = data ∧
      (∀ d k, P.chal d k = negacyclic (c d k)) ∧ P.Ok ∧ Pieces P ∧ Mldsa65 P.toSetting ∧
      KeyFree (fun _ l => l) P (1 / 2 ^ 64) ∧ ENNReal.ofReal (J / 2000000) ≤ P.pass ∧ P.pass ≤ J / (60000 : ℕ) := by
  obtain ⟨P, h1, h2, h3, h4, h5, h6, h7, h8⟩ := witness_many J data c hm hc
  have hJ' : (J : ℝ) ≤ 40000 := by exact_mod_cast hJ
  exact ⟨P, h1, h2, h3, h4, h5, h6, (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_left (Nat.cast_nonneg J) (by positivity) (by linarith))).trans h7, h8⟩

end LowerBounds.Reject.Talk.Block
