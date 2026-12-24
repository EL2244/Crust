import LowerBounds.Reject.Talk.Calls.Held.Proof.Same
import LowerBounds.Reject.Talk.Calls.Proof.Numbers
/-! # The bound for calls that hold terms -/
noncomputable section
namespace LowerBounds.Reject.Talk.Held
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State hell Weights level gain discount rarity)
open scoped ENNReal NNReal

variable {T R n J : ℕ} {D Ω Msg C Γ : Type} [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace Γ] [Fintype C]
  {P : Held T R n J D Ω Msg C Γ}

variable {I : Finset (Fin T)}

theorem sums_share (j : Fin T) (r : Fin R) :
    P.sums.share j r = P.share j r + ∑ c, if j ∈ P.parties c then P.callShare c r else 0 := by
  change ∑ e ∈ P.reach j, e.elim (P.share j) P.callShare r = _
  rw [reach, sum_filter, Fintype.sum_option]
  simp

/-- No call is counted twice in the sums of a set with no edge inside. -/
theorem sum_share_le (h : P.PiecesOk) (hI : P.NoEdge I) (r : Fin R) : ∑ j ∈ I, P.sums.share j r ≤ 1 := by
  simp_rw [sums_share]
  rw [sum_add_distrib, sum_comm]
  refine le_trans (add_le_add (sum_le_sum_of_subset_of_nonneg (subset_univ I) fun j _ _ => h.2.1 j r)
    (sum_le_sum fun c _ => ?_)) (h.2.2.2.1 r)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_of_le_one_left (h.2.2.1 c r) ?_
  exact_mod_cast card_le_one.2 fun i hi j hj =>
    hI c i (mem_filter.1 hi).1 j (mem_filter.1 hj).1 (mem_filter.1 hi).2 (mem_filter.1 hj).2

theorem share_le_one (h : P.PiecesOk) (j : Fin T) (r : Fin R) : P.sums.share j r ≤ 1 := by
  simpa using sum_share_le (I := {j}) h (fun _ _ hi _ hj _ _ => (mem_singleton.1 hi).trans (mem_singleton.1 hj).symm) r

theorem reduce_pieces (h : P.PiecesOk) : (P.reduce I).gauss.PiecesOk := by
  have hT : (0 : ℝ) < T + 1 := by positivity
  refine ⟨fun r => mul_pos (sqrt_pos.2 hT) (h.1 r), fun j r => div_pos (h.2.2.2.2 j r) hT, fun r => ?_⟩
  change ∑ j, P.sums.share j r / (T + 1) ≤ 1
  rw [← sum_div, div_le_one hT]
  refine (sum_le_card_nsmul _ _ 1 fun j _ => share_le_one h j r).trans ?_
  simp

theorem reduce_wide {τ b₀ : ℝ} {w : Fin R → ℝ} (hτ : 0 < τ) (hw : Weights n τ w) (hW : P.sums.gauss.Wide τ w b₀) :
    (P.reduce I).gauss.Wide τ w (b₀ / √(T + 1)) := fun j => by
  have hT : (0 : ℝ) < T + 1 := by positivity
  have e : ∀ r, (n * τ * (P.reduce I).gauss.spread j r ^ 2 / (P.reduce I).gauss.width r ^ 2 / w r) ^ w r =
      (n * τ * P.sums.gauss.spread j r ^ 2 / P.sums.gauss.width r ^ 2 / w r) ^ w r * (1 / (T + 1) : ℝ) ^ w r :=
    fun r => by
      have := hw.1 r
      rw [← mul_rpow (by positivity) (by positivity)]
      change (n * τ * P.sums.spread j r ^ 2 / (√(T + 1) * P.width r) ^ 2 / w r) ^ w r =
        (n * τ * P.sums.spread j r ^ 2 / P.width r ^ 2 / w r * (1 / (T + 1))) ^ w r
      rw [mul_pow, sq_sqrt hT.le]
      congr 1
      simp only [div_eq_mul_inv, mul_inv]; ring
  simp_rw [e]
  rw [prod_mul_distrib, ← rpow_sum_of_pos (by positivity), hw.2.1, rpow_one, div_pow, sq_sqrt hT.le, mul_one_div]
  exact div_le_div_of_nonneg_right (hW j) hT.le

theorem lowerBound_holds : LowerBound := by
  intro T R n J D Ω Msg C Γ _ _ _ _ _ P τ ε b₀ K κ w I hP hp hτ hc hw hW hε hk hK hI hx hκ0 hκ2 hκb
  classical
  set x := gain ε K with hxd
  have hx0 : 0 < x := mul_pos (sqrt_pos.2 hε) (by positivity)
  have h2 : 0 < 1 - #I * x := sub_pos.2 hx
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp [Calls.pass]
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hle : P.pass ≤ 1 := Calls.pass_le_one hP.1
  rcases I.eq_empty_or_nonempty with rfl | hne
  · exact hle.trans (ENNReal.one_le_ofReal.2 (by simpa using hJ1))
  have hI1 : (1 : ℝ) ≤ #I := by exact_mod_cast hne.card_pos
  have h1 : 0 < 1 - x := by nlinarith
  rcases hκ0.eq_or_lt with rfl | hκ
  · refine hle.trans (ENNReal.one_le_ofReal.2 (one_le_mul_of_one_le_of_one_le hJ1 ?_))
    rw [one_le_div h2, neg_zero, exp_zero]
    exact (sub_le_self _ (by positivity)).trans (one_le_pow₀ ((one_le_div h1).2 (by linarith)))
  have hT : (0 : ℝ) < T + 1 := by positivity
  have hb : b₀ / √(T + 1) ≠ 0 := div_ne_zero (by rintro rfl; simp at hκb; linarith) (sqrt_pos.2 hT).ne'
  have hη : 0 < x / (1 - x) := by positivity
  have hL := Gauss.level_pos hK
  have hQ : (P.reduce I).Ok := reduce_ok hP
  have hq : (P.reduce I).gauss.PiecesOk := reduce_pieces hp
  have hW' : (P.reduce I).gauss.Wide τ w (b₀ / √(T + 1)) := reduce_wide hτ hw hW
  have hkept : ∀ j, 0 ≤ (P.reduce I).gauss.kept j τ K κ w := fun j => by
    have := (P.reduce I).gauss.inverse_nonneg j hτ hw
    unfold Gauss.Model.kept; positivity
  have hl : (1 + 1 / (x / (1 - x))) * (1 + √(rarity K)) ^ 2 * ε = x := by
    have : (1 + √(rarity K)) ^ 2 * ε = x ^ 2 := by rw [hxd, gain, mul_pow, sq_sqrt hε.le]; ring
    rw [mul_assoc, this]; field_simp; ring
  have hG : ∀ j, ∃ G, (∀ v k, Measurable (G v k)) ∧ (j ∈ I →
      (P.reduce I).simError j ((P.reduce I).chance j) G ≤ ENNReal.ofReal ε * (P.reduce I).pass) := fun j => by
    by_cases hj : j ∈ I
    · obtain ⟨G, h3, h4⟩ := reduce_keyFree hP hp hI hk j hj
      exact ⟨G, h3, fun _ => h4⟩
    · exact ⟨fun _ _ _ => 0, fun _ _ => measurable_const, fun h => absurd h hj⟩
  choose G hG herr using hG
  have hprod : ∏ j ∈ I, (P.reduce I).gauss.kept j τ K κ w ≤ exp (-κ) ^ #I := by
    refine prod_kept_le hq hτ hw hW' hK hκ I (β := 1 / (T + 1)) (fun r => ?_) (hκb.trans (le_of_eq ?_))
    · change ∑ j ∈ I, P.sums.share j r / (T + 1) ≤ _
      rw [← sum_div]; exact div_le_div_of_nonneg_right (sum_share_le hp hI r) hT.le
    · rw [div_div_eq_mul_div, div_one, ← mul_assoc, sqrt_mul' _ hT.le]
      have := (sqrt_pos.2 hT).ne'
      field_simp
  have := hQ.1.1
  have main := mean_le (P.reduce I).data I (Calls.pass_at_le_one hQ)
    (err := fun j => (P.reduce I).errorAt j ((P.reduce I).chance j) (G j))
    (fun j _ => Setting.measurable_errorAt hQ.1 j (Calls.measurable_chance hQ j) (hG j))
    (b := J * (exp (-κ) / (1 - x)) ^ #I) (lam := (1 + 1 / (x / (1 - x))) * (1 + √(rarity K)) ^ 2) (by positivity)
    (by positivity) hε.le (by rwa [hl]) (fun d => ?_) herr
  · rw [hl, mul_div_assoc] at main
    exact (reduce_pass (I := I) hP hp).symm.trans_le main
  refine (Calls.pass_at hQ hq hτ (fun d => hc d.1) hw (Gauss.Model.spread_ne hb hW') hK hκ hκ2 hη hG d
    (I := fun _ : Fin 1 => I) (fun _ => Subset.refl I) ((reduce_noEdge hP hI).leaves d)
    (b := ENNReal.ofReal ((exp (-κ) / (1 - x)) ^ #I)) fun _ => ?_).trans (le_of_eq ?_)
  · rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => mul_nonneg (by positivity) (hkept j)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [prod_mul_distrib, prod_const, show 1 + x / (1 - x) = 1 / (1 - x) by field_simp; ring,
      div_eq_mul_one_div (exp _), mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right hprod (by positivity)
  · rw [ENNReal.ofReal_mul (Nat.cast_nonneg J), ENNReal.ofReal_natCast, Nat.cast_one, one_mul]

/-- Hard sums of key parts are wide. The condition reads no share, so equal ones serve. -/
theorem Mldsa65.wide {P : Held T 11 256 J D Ω Msg C Γ} (h : P.Mldsa65) :
    P.sums.gauss.Wide 49 Gauss.weight65 0.020277 := by
  have hT : (0 : ℝ) < T + 1 := by positivity
  refine Gauss.wide65 (M := ⟨PMF.pure (), fun _ => Gauss.negacyclic fun k => if k.val < 49 then 1 else 0, P.width,
      fun _ _ => 1 / (T + 1), P.sums.spread, fun _ _ => 0⟩)
    ⟨fun _ => ⟨measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩, ⟨h.1.1, fun _ _ => one_div_pos.2 hT, fun _ => ?_⟩,
      h.2.1, fun _ => ⟨_, isChallenge_ones, rfl⟩, h.2.2.2⟩
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div, div_le_one hT]
  linarith

theorem Mldsa65.challengesOk {P : Held T 11 256 J D Ω Msg C Γ} (h : P.Mldsa65) : P.ChallengesOk 49 := fun d k => by
  obtain ⟨c, hc, e⟩ := h.2.2.1 d k
  rw [e]; exact Gauss.negacyclic_ok hc

theorem count_le [Countable Msg] {P : Held T 11 256 1 D Ω Msg C Γ} (hP : P.Ok) (h : P.Mldsa65)
    (hk : P.KeyFree (1 / 2 ^ 64)) (hI : P.NoEdge I) {a N : ℕ} {s κ : ℝ} (ha : a ≤ #I) (hs : s ^ 2 ≤ 0.96465 * a)
    (hκ0 : 0 ≤ κ) (hκ2 : κ ≤ 2) (hκ : κ ≤ level 8 * s * 0.020277) (hN : 0 < N) (hT : a * (0.009338 : ℝ) < 1)
    (hc : 1 * N ≤ ((∑ i ∈ range 10, κ ^ i / i.factorial) * (1 - 0.009338)) ^ a * (1 - a * 0.009338)) :
    P.pass ≤ 1 / (N : ℝ≥0∞) := by
  obtain ⟨I', hI', rfl⟩ := exists_subset_card_eq ha
  have hT' : #I' * gain (1 / 2 ^ 64) 8 ≤ #I' * 0.009338 :=
    mul_le_mul_of_nonneg_left Gauss.gain_eight (Nat.cast_nonneg _)
  refine (lowerBound_holds T 11 256 1 D Ω Msg C Γ P 49 (1 / 2 ^ 64) 0.020277 8 κ Gauss.weight65 I' hP h.1 (by norm_num)
    h.challengesOk Gauss.weights65 h.wide (by norm_num) hk (by norm_num)
    (fun c i hi j hj => hI c i (hI' hi) j (hI' hj)) (hT'.trans_lt hT) hκ0 hκ2
    (kappa_at (by norm_num) (Nat.cast_nonneg _) hs hκ)).trans ?_
  rw [← ofReal_one_div hN, Nat.cast_one]
  exact ENNReal.ofReal_le_ofReal
    (count_at Gauss.gain_eight (Nat.cast_nonneg _) hκ0 one_pos (by exact_mod_cast hN) (by norm_num) hT hc)

theorem attemptsMldsa65_holds : AttemptsMldsa65 := by
  intro T D Ω Msg C Γ _ _ _ _ _ P I hP h hk hI
  refine ⟨fun ha => ?_, fun ha => ?_, fun ha => ?_, fun ha => ?_⟩
  · refine count_le hP h hk hI (N := 66) (s := 2.94649) (κ := 0.4852) ha ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [level, sum_range_succ, Nat.factorial]
  · refine count_le hP h hk hI (N := 137) (s := 3.105881) (κ := 0.511457) ha ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [level, sum_range_succ, Nat.factorial]
  · refine count_le hP h hk hI (N := 1500) (s := 3.5412) (κ := 0.5831) ha ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [level, sum_range_succ, Nat.factorial]
  · refine count_le hP h hk hI (N := 60000) (s := 4.04957) (κ := 0.66685) ha ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [level, sum_range_succ, Nat.factorial]

end LowerBounds.Reject.Talk.Held
