import LowerBounds.Reject.Talk.Split.Main
import LowerBounds.Reject.Talk.Witness.Mldsa
import LowerBounds.Reject.Talk.Proof.Numbers
/-! # The premises under a chosen split can be met

If the coin comes from a countable set and each protocol has a key-free proof, so does the mixture. -/
noncomputable section
namespace LowerBounds.Reject.Talk.Split
open MeasureTheory
open scoped ENNReal

theorem keyFree_of_each {T R n J : ℕ} {A D Ω Msg : Type} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    [MeasurableSpace D] [MeasurableSpace Ω] (μ : Measure A) {P : A → Plain T R n J D Ω Msg} {ε : ℝ}
    (h : ∀ a, (P a).KeyFree ε) : KeyFree μ P ε := fun j => by
  choose G hG he using fun a => h a j
  exact ⟨G, hG, Measurable.of_discrete,
    (lintegral_mono he).trans (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).le⟩

variable {D : Type} [MeasurableSpace D]

/-- Seventeen parties, of which party `a` holds a fifth of the nonce's variance and each other party a twentieth. -/
def uneven (a : Fin 17) (data : Measure D) (c : D → Fin 256 → ℤ) : Setting 17 11 256 1 D ℝ :=
  { setting65 17 data c 6.3 1.41 with share := fun j _ => if j = a then 1 / 5 else 1 / 20 }

theorem mldsa65_uneven (a : Fin 17) (data : Measure D) {c : D → Fin 256 → ℤ} (hc : ∀ d, IsChallenge (c d)) :
    Mldsa65 (uneven a data c) := by
  have h := mldsa65_setting65 (T := 17) (data := data) (by norm_num) hc
  refine ⟨⟨h.1.1, fun j r => ?_, fun r => ?_⟩, rfl, h.2.2.1, h.2.2.2⟩
  · change (0 : ℝ) < if j = a then 1 / 5 else 1 / 20
    split_ifs <;> norm_num
  · change ∑ j : Fin 17, (if j = a then 1 / 5 else 1 / 20 : ℝ) ≤ 1
    have e : ∀ j : Fin 17, (if j = a then 1 / 5 else 1 / 20 : ℝ) = 1 / 20 + if j = a then 3 / 20 else 0 := fun j => by
      split_ifs <;> norm_num
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    norm_num

theorem moment_uneven (a : Fin 17) (data : Measure D) {c : D → Fin 256 → ℤ} (hc : ∀ d, IsChallenge (c d)) (j : Fin 17)
    (d : D) : ∫⁻ x, ENNReal.ofReal ((uneven a data c).gauss.ratio j ((uneven a data c).chal d 0) x ^ (58 + 1))
      ∂(uneven a data c).gauss.stateDist j ≤ ENNReal.ofReal (4.229 ^ 5 * 7.792 ^ 6) := by
  have key : ∀ N : ℕ, 0 < N → N ≤ 20 → (if j = a then 1 / 5 else 1 / 20 : ℝ) = 1 / N →
      ∫⁻ x, ENNReal.ofReal ((uneven a data c).gauss.ratio j ((uneven a data c).chal d 0) x ^ (58 + 1))
        ∂(uneven a data c).gauss.stateDist j ≤ ENNReal.ofReal (4.229 ^ 5 * 7.792 ^ 6) := fun N h0 h1 e => by
    have hN : (0 : ℝ) < N := by exact_mod_cast h0
    have hN' : (N : ℝ) ≤ 20 := by exact_mod_cast h1
    have h := Gauss.moment_equal (T := N) (data := PMF.pure ()) (c := fun _ => c d) (acc := fun _ _ => 0) h0
      (fun _ => hc d) 58 (y₁ := 0.5758) (y₂ := 0.4557) (X₁ := 4.229) (X₂ := 7.792) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by field_simp; push_cast; linarith) (by field_simp; push_cast; linarith)
      (by norm_num) (by norm_num) ⟨0, h0⟩ ()
    simp only [Gauss.Model.ratio, Gauss.Model.pieceDensity, Gauss.Model.pieceVar, Gauss.Model.stateDist,
      Gauss.Model.keyDist, Gauss.Model.pieceDist, Gauss.equal65, uneven, setting65, Setting.gauss, e] at h ⊢
    exact h
  by_cases hj : j = a
  · exact key 5 (by norm_num) (by norm_num) (by rw [if_pos hj]; norm_num)
  · exact key 20 (by norm_num) le_rfl (by rw [if_neg hj]; norm_num)

/-- At 17 parties, let a public coin pick the party that holds a fifth of the nonce's variance, while each other party
holds a twentieth. For any distribution of the coin and of ML-DSA-65 challenges, some protocol of messages alone meets
the premises and passes between once in 7,000,000 and once in 60,000 attempts. The proof takes the local cut, spoken in
turn, and the upper end comes from the claim. -/
theorem witness (μ : Measure (Fin 17)) [IsProbabilityMeasure μ] {D : Type} [MeasurableSpace D] (data : Measure D)
    [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ) (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) :
    ∃ P : Fin 17 → Plain 17 11 256 1 D ℝ Bool, (∀ a j r, (P a).share j r = if j = a then 1 / 5 else 1 / 20) ∧
      (∀ a, (P a).data = data ∧ (∀ d k, (P a).chal d k = Gauss.negacyclic (c d)) ∧ Mldsa65 (P a).toSetting) ∧
      (∀ a, (P a).Ok ∧ (P a).gauss.PiecesOk ∧ (P a).ChallengesOk 49 ∧ (P a).gauss.Wide 49 Gauss.weight65 0.020277) ∧
      KeyFree μ P (1 / 2 ^ 64) ∧ 1 / ((7000000 : ℕ) : ℝ≥0∞) ≤ pass μ P ∧ pass μ P ≤ ENNReal.ofReal (1 / 60000) := by
  have hM := fun a => mldsa65_uneven a data hc
  have h := fun a => cut_turns (S := uneven a data c) (g := 0.3957) (ε := 1 / 2 ^ 64) (s := 58)
    (by exact ok_setting65 (T := 17) (data := data) (ρ₁ := 6.3) (ρ₂ := 1.41) hm) rfl (hM a).1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (moment_uneven a data hc) (Gauss.error_le (by norm_num) (by norm_num) (by norm_num))
  refine ⟨fun a => turns (uneven a data c) (cutKeep (uneven a data c) 0.3957), fun _ _ _ => rfl,
    fun a => ⟨rfl, fun _ _ => rfl, hM a⟩,
    fun a => ⟨(h a).1, (hM a).1, (hM a).challengesOk, (hM a).wide⟩, keyFree_of_each μ fun a => (h a).2.1,
    le_trans ?_ (lintegral_mono fun a => (h a).2.2), ?_⟩
  · rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_pow (by norm_num)]
    exact Gauss.one_div_le_ofReal (by norm_num) (by norm_num)
  have hx := Gauss.gain_eight
  refine (lowerBound 17 11 256 1 (Fin 17) D ℝ Bool μ _ 49 (1 / 2 ^ 64) 8 0.66685 (fun _ => 0.020277)
    (fun _ => Gauss.weight65) (fun a => ⟨(h a).1, (hM a).1, (hM a).challengesOk, Gauss.weights65, (hM a).wide,
      kappa_le (s := 4.04957) (by norm_num) (by norm_num) (by unfold Gauss.level; norm_num)⟩) (by norm_num) (by norm_num)
    (keyFree_of_each μ fun a => (h a).2.1) (by norm_num) (by push_cast; linarith) (by norm_num) (by norm_num)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [Nat.cast_one, one_mul]
  exact bound_le_count (a := 17) (b := (17 : ℕ)) (κ := 0.66685) (N := 60000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)

end LowerBounds.Reject.Talk.Split
