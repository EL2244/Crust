import LowerBounds.Reject.AnyLaw.Covariance.Proof.NumbersLines
import LowerBounds.Reject.AnyLaw.Covariance.Proof.JointMass
/-! # The counts for plain tests and for free inputs -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Covariance
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Gauss (Vec Hard width65)
open scoped ENNReal NNReal

/-- What a whole share of the first block's variance weighs. -/
def weight₁ (ω : ℝ) : ℝ := (ω * (11 / 28 / 6.3)) ^ 2 * 124000 ^ 2 / (1280 * 49)

/-- What a whole share of the second block's variance weighs. -/
def weight₂ (ω : ℝ) : ℝ := (ω * (17 / 28 / 1.41)) ^ 2 * 24500 ^ 2 / (1536 * 49)

/-- The mass of one party's envelope lies under a line in its shares of the variance. -/
theorem party_le (H : OnePiece) {K a b ω : ℝ} (hK : 1 ≤ K) (hω : 0 ≤ ω) (G : AllGood K a b ω)
    {C : Matrix (Fin 256) (Fin 256) ℝ} {f : Vec 11 256 → ℝ≥0} {ρ₁ ρ₂ α₁ α₂ : ℝ} (hC : ChallengeOk 49 C) (hf : Measurable f)
    (hf1 : ∫⁻ y, f y = 1) (h1 : 0 < ρ₁) (h2 : 0 < ρ₂) (hard : Hard ρ₂ ρ₁) (a1 : 0 ≤ α₁) (a2 : 0 ≤ α₂)
    (hS : Shares C (volume.withDensity fun y => f y) 124000 24500 α₁ α₂) :
    ∫⁻ z, envelope (keyDist 256 (blocks ρ₁ ρ₂)) (tail K) (fun u => f (z - mul C u)) ≤
      ENNReal.ofReal (a + b * (weight₁ ω * α₁ + weight₂ ω * α₂ + 1 / 10 ^ 6)) := by
  obtain ⟨v₁, v₂, p1, p2, q1, q2, hv⟩ := ranges h1 h2 hard
  obtain ⟨h, k₂, c₀, c₁, hh, hk, hν, hΩ, h0, h1', hF, ha, hb⟩ := G v₁ v₂ p1 p2 hv
  have w1 : 0 ≤ weight₁ ω := by unfold weight₁; positivity
  have w2 : 0 ≤ weight₂ ω := by unfold weight₂; positivity
  have hs : 0 < weight₁ ω * α₁ + weight₂ ω * α₂ + 1 / 10 ^ 6 := by positivity
  refine (piece_le H (by norm_num) (by norm_num) hC hf hf1 (fun r => by unfold blocks; split_ifs <;> assumption) hK
    (by norm_num) hk hν (fun r => by unfold blocks; split_ifs <;> positivity) hs ?_ hh hΩ h0 h1' hF).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · have e1 : ω * v₁ / 5 / ((256 : ℕ) * 49 * ρ₁) ≤ ω * (11 / 28 / 6.3) / (1280 * 49) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have := mul_le_mul_of_nonneg_left q1 hω
      norm_num at this ⊢; linarith
    have e2 : ω * v₂ / 6 / ((256 : ℕ) * 49 * ρ₂) ≤ ω * (17 / 28 / 1.41) / (1536 * 49) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have := mul_le_mul_of_nonneg_left q2 hω
      norm_num at this ⊢; linarith
    rw [← sum_filter_add_sum_filter_not univ fun r : Fin 11 => r.val < 5]
    simp only [not_lt]
    refine (add_le_add
      ((sum_le_sum (g := fun r => ENNReal.ofReal ((ω * (11 / 28 / 6.3) / (1280 * 49)) ^ 2) * trace C _ r) fun r hr => ?_).trans
        ((mul_sum _ _ _).symm.trans_le (mul_le_mul_right hS.1 _)))
      ((sum_le_sum (g := fun r => ENNReal.ofReal ((ω * (17 / 28 / 1.41) / (1536 * 49)) ^ 2) * trace C _ r) fun r hr => ?_).trans
        ((mul_sum _ _ _).symm.trans_le (mul_le_mul_right hS.2 _)))).trans ?_
    · simp only [blocks, if_pos (mem_filter.1 hr).2]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) e1 2)) _
    · simp only [blocks, if_neg (not_lt.2 (mem_filter.1 hr).2)]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) e2 2)) _
    · rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (le_add_of_nonneg_right (by norm_num)))
      unfold weight₁ weight₂; ring
  · linarith [mul_le_mul_of_nonneg_right hb hs.le]

/-- No split of the variance does better than the equal one. -/
theorem prod_line_le {T : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {s : Fin T → ℝ} (hs : ∀ j, 0 ≤ s j) (h : ∑ j, s j ≤ T) :
    ∏ j, (a + b * s j) ≤ (a + b) ^ T := by
  have one : ∀ j, a + b * s j ≤ (a + b) * exp (b / (a + b) * (s j - 1)) := fun j =>
    le_trans (le_of_eq (by field_simp; ring))
      (mul_le_mul_of_nonneg_left (add_one_le_exp (b / (a + b) * (s j - 1))) (by positivity))
  refine (prod_le_prod₀ (fun j _ => by have := hs j; positivity) fun j _ => one j).trans ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← exp_sum, ← mul_sum]
  refine mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_))
  simpa [sum_sub_distrib] using h

theorem prod_shares_le {T : ℕ} {a b ω : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hω : weight₁ ω + weight₂ ω + T * (1 / 10 ^ 6) ≤ T)
    {α₁ α₂ : Fin T → ℝ} (h0 : ∀ j, 0 ≤ α₁ j ∧ 0 ≤ α₂ j) (h1 : ∑ j, α₁ j ≤ 1) (h2 : ∑ j, α₂ j ≤ 1) :
    ∏ j, ENNReal.ofReal (a + b * (weight₁ ω * α₁ j + weight₂ ω * α₂ j + 1 / 10 ^ 6)) ≤ ENNReal.ofReal ((a + b) ^ T) := by
  have w1 : 0 ≤ weight₁ ω := by unfold weight₁; positivity
  have w2 : 0 ≤ weight₂ ω := by unfold weight₂; positivity
  have hs : ∀ j, 0 ≤ weight₁ ω * α₁ j + weight₂ ω * α₂ j + 1 / 10 ^ 6 := fun j => by
    have := (h0 j).1; have := (h0 j).2; positivity
  rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => by have := hs j; positivity]
  refine ENNReal.ofReal_le_ofReal (prod_line_le ha hb hs ?_)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith [mul_le_of_le_one_right w1 h1, mul_le_of_le_one_right w2 h2]

/-- Tonelli's theorem for a product of functions of the entries of a tuple. -/
theorem lintegral_prod_entries {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] :
    ∀ {T : ℕ} (f : Fin T → X → ℝ≥0∞), (∀ j, Measurable (f j)) →
      ∫⁻ z, ∏ j, f j (z j) ∂Measure.pi (fun _ => μ) = ∏ j, ∫⁻ x, f j x ∂μ
  | 0, f, _ => by simp
  | T + 1, f, hf => by
    rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (T + 1) => μ) 0).symm).lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _)]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ,
      Fin.insertNth_zero', Fin.cons_zero, Fin.cons_succ]
    rw [← lintegral_prod_entries μ (fun j => f j.succ) fun j => hf _]
    exact lintegral_prod_mul (μ := μ) (ν := Measure.pi fun _ : Fin T => μ) (f := f 0) (g := fun z : Fin T → X => ∏ j, f j.succ (z j)) (hf 0).aemeasurable
      (Finset.measurable_prod _ fun j _ => (hf _).comp (measurable_pi_apply j)).aemeasurable

variable {T : ℕ} {D : Type} [MeasurableSpace D]

/-- Under each value of the data, covariances under the reference give shares that sum to at most 1. -/
theorem Narrow.shares {P : Parties T D (Vec 11 256) (Vec 11 256)} (hN : Narrow P) {C : Matrix (Fin 256) (Fin 256) ℝ}
    (hC : ChallengeOk 49 C) (d : D) : ∃ α₁ α₂ : Fin T → ℝ, (∀ j, 0 ≤ α₁ j ∧ 0 ≤ α₂ j) ∧ ∑ j, α₁ j ≤ 1 ∧ ∑ j, α₂ j ≤ 1 ∧
      ∀ j, Shares C (P.pieceDist j d) 124000 24500 (α₁ j) (α₂ j) := by
  have key : ∀ (s : Finset (Fin 11)) (c : ℝ), 0 < c → ∑ r ∈ s, width65 r ^ 2 * (256 * 49) = c →
      ∃ α : Fin T → ℝ, (∀ j, 0 ≤ α j) ∧ ∑ j, α j ≤ 1 ∧
        ∀ j, ∑ r ∈ s, trace C (P.pieceDist j d) r ≤ ENNReal.ofReal (α j * c) := fun s c hc e => by
    have h : ∑ j, ∑ r ∈ s, trace C (P.pieceDist j d) r ≤ ENNReal.ofReal c := by
      rw [sum_comm, ← e, ENNReal.ofReal_sum_of_nonneg fun r _ => by positivity]
      exact sum_le_sum fun r _ => narrow_trace hN hC d r
    have fin : ∀ j, ∑ r ∈ s, trace C (P.pieceDist j d) r ≠ ∞ := fun j =>
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((single_le_sum (fun _ _ => zero_le) (mem_univ j)).trans h)
    refine ⟨fun j => (∑ r ∈ s, trace C (P.pieceDist j d) r).toReal / c, fun j => by positivity, ?_, fun j => ?_⟩
    · rw [← sum_div, div_le_one hc, ← ENNReal.toReal_sum fun j _ => fin j]
      exact ENNReal.toReal_le_of_le_ofReal hc.le h
    · rw [div_mul_cancel₀ _ hc.ne', ENNReal.ofReal_toReal (fin j)]
  obtain ⟨α₁, p1, q1, r1⟩ := key (univ.filter fun r => r.val < 5) (1280 * 49 * 124000 ^ 2) (by norm_num) (by
    rw [sum_filter]; simp [width65, Fin.sum_univ_succ]; norm_num)
  obtain ⟨α₂, p2, q2, r2⟩ := key (univ.filter fun r => 5 ≤ r.val) (1536 * 49 * 24500 ^ 2) (by norm_num) (by
    rw [sum_filter]; simp [width65, Fin.sum_univ_succ]; norm_num)
  exact ⟨α₁, α₂, fun j => ⟨p1 j, p2 j⟩, q1, q2, fun j => ⟨r1 j, r2 j⟩⟩

theorem low_le (H : OnePiece) {K a b ω : ℝ} (hK : 1 ≤ K) (hω : 0 ≤ ω) (G : AllGood K a b ω)
    {P : Parties T D (Vec 11 256) (Vec 11 256)} {C : D → Matrix (Fin 256) (Fin 256) ℝ} (hP : P.Ok) (hM : Mldsa65 P C)
    (j : Fin T) (d : D) {α₁ α₂ : ℝ} (a1 : 0 ≤ α₁) (a2 : 0 ≤ α₂) (hS : Shares (C d) (P.pieceDist j d) 124000 24500 α₁ α₂) :
    ∫⁻ z, P.low (tail K) j d z ∂P.vol ≤ ENNReal.ofReal (a + b * (weight₁ ω * α₁ + weight₂ ω * α₂ + 1 / 10 ^ 6)) := by
  obtain ⟨hv, hC, hk⟩ := hM
  obtain ⟨ρ₁, ρ₂, p1, p2, hard, key⟩ := hk j
  rw [Parties.pieceDist, hv] at hS
  simp only [Parties.low, hv, key, (hC d).2]
  exact party_le H hK hω G (hC d).1 ((hP.2.2.2.1 j).1.comp measurable_prodMk_left) (hv ▸ (hP.2.2.2.1 j).2 d) p1 p2 hard
    a1 a2 hS

/-- The numbers at one size: a cut `K`, a bound `x` on what the error gains, and a line. -/
def Enough (T N : ℕ) : Prop :=
  ∃ K x a b ω : ℝ, 1 ≤ K ∧ gain (1 / 2 ^ 64) (tail K) ≤ x ∧ T * x < 1 ∧ x < 1 ∧ 0 < a ∧ 0 ≤ b ∧ 0 ≤ ω ∧ AllGood K a b ω ∧
    weight₁ ω + weight₂ ω + T * (1 / 10 ^ 6) ≤ T ∧ 0 < N ∧ N * (a + b) ^ T ≤ (1 - T * x) * (1 - x) ^ T ∧
    N * (a + b) ^ T ≤ (1 - x) ^ (2 * T)

theorem gain_cut {K y E S x : ℝ} (hK : 1 ≤ K) (hy : K ^ 2 / 2 = (31 : ℕ) + y) (h0 : 0 ≤ y) (h1 : y ≤ 1)
    (hE : ∑ m ∈ range 8, y ^ m / m.factorial + y ^ 8 * (((8 : ℕ) : ℝ) + 1) / ((8 : ℕ).factorial * (8 : ℕ)) ≤ E) (hS : 0 ≤ S)
    (h : (K + 1 / K) * 2.50663 * (2.7182818286 ^ 31 * E) ≤ S ^ 2) (hx : 1 / 2 ^ 32 * (1 + S) ≤ x) :
    gain (1 / 2 ^ 64) (tail K) ≤ x := by
  refine (gain_tail_le _ hK).trans ((Gauss.gain_le (by linarith) ?_ hS h).trans hx)
  rw [hy, exp_add]
  exact mul_le_mul (Gauss.exp_nat_le 31) ((Real.exp_bound' h0 h1 (by norm_num)).trans hE) (exp_pos _).le (by positivity)

theorem enough {T N : ℕ} (h : (T, N) ∈ [(9, 61), (13, 1280), (17, 44000)]) : Enough T N := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨7.9, 0.006237, _, _, _, by norm_num, gain_cut (y := 0.205) (E := 1.227526) (S := 26786000) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, allGood_nine, by unfold weight₁ weight₂; norm_num, by norm_num, by norm_num,
      by norm_num⟩
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num
  · refine ⟨7.95, 0.007627, _, _, _, by norm_num, gain_cut (y := 0.60125) (E := 1.8244) (S := 32755000) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, allGood_thirteen, by unfold weight₁ weight₂; norm_num, by norm_num,
      by norm_num, by norm_num⟩
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num
  · exact ⟨8, 0.009338, _, _, _, by norm_num, (gain_tail_le _ (by norm_num)).trans Gauss.gain_eight, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, allGood_seventeen, by unfold weight₁ weight₂; norm_num,
      by norm_num, by norm_num, by norm_num⟩

theorem le_one_div_of {p : ℝ≥0∞} {c c' B : ℝ} {N : ℕ} (hN : 0 < N) (hB : 0 < B) (h1 : N * B ≤ c) (h2 : c ≤ c')
    (h : ENNReal.ofReal c' * p ≤ ENNReal.ofReal B) : p ≤ 1 / N := by
  have h3 : ENNReal.ofReal B * (N * p) ≤ ENNReal.ofReal B * 1 := by
    rw [mul_one, ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hB.le, mul_comm B]
    exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal (h1.trans h2)) _).trans h
  rw [ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hN.ne')) (.inl (ENNReal.natCast_ne_top N)), mul_comm]
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hB).ne' ENNReal.ofReal_ne_top).1 h3

theorem attemptsPlain_of (h1 : OnePiece) (h2 : PlainTests) (h3 : Reached) : AttemptsPlain := by
  intro T N D Ω Msg _ _ _ P C hTN hP hM hN hk
  obtain ⟨K, x, a, b, ω, hK, hx, hTx, hx1, ha, hb, hω, G, hw, hN0, hc, -⟩ := enough hTN
  have hT := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg T)
  have main := h2 T D _ _ Ω Msg P _ _ hP (by norm_num) hk (tail_pos K) (tail_le_one K) (hT.trans_lt hTx)
  refine le_one_div_of hN0 (by positivity) hc
    (mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) (by linarith) T) (pow_nonneg (by linarith) T) (by linarith))
    (main.trans ?_)
  have := hP.1.2.1
  have := hP.1.1.1
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal ((a + b) ^ T)) fun d => ?_).trans (by simp)
  obtain ⟨α₁, α₂, p0, p1, p2, hS⟩ := hN.shares (hM.2.1 d).1 d
  refine (lintegral_mono fun z =>
    mul_le_of_le_one_right' (ENNReal.coe_le_one_iff.2 (hP.1.2.2.2.2.2.2.2.2 d _))).trans ?_
  rw [lintegral_prod_entries P.vol (fun j => P.low (tail K) j d) fun j => ?_]
  · exact (prod_le_prod' fun j _ => low_le h1 hK hω G hP.1 hM j d (p0 j).1 (p0 j).2 (hS j)).trans
      (prod_shares_le ha hb hw p0 p1 p2)
  · have := hP.1.2.2.1 j
    exact (h3 _ _ (P.key j) (fun z u => P.piece j d (z - P.shift d u)) _
      (((hP.1.2.2.2.1 j).1.comp measurable_prodMk_left).comp
        (measurable_fst.sub ((hP.1.2.2.2.2.1.comp measurable_prodMk_left).comp measurable_snd)))
      (tail_pos K) (tail_le_one K)).2

theorem attemptsFree_of (h1 : OnePiece) (h2 : FreeInputs) : AttemptsFree := by
  intro T N D _ M C hTN hM h65 ⟨α₁, α₂, p0, p1, p2, hS⟩ hk
  obtain ⟨K, x, a, b, ω, hK, hx, -, hx1, ha, hb, hω, G, hw, hN0, -, hc⟩ := enough hTN
  have main := h2 T D _ _ M _ _ _ hM (by norm_num) hk (tail_pos K) (tail_le_one K) (hx.trans_lt hx1) fun j d =>
    low_le h1 hK hω G hM.1 h65 j d (p0 j).1 (p0 j).2 (hS j d)
  exact le_one_div_of hN0 (by positivity) hc (pow_le_pow_left₀ (by linarith) (by linarith) _)
    (main.trans (prod_shares_le ha hb hw p0 p1 p2))

end LowerBounds.Reject.AnyLaw.Covariance
