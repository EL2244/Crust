import LowerBounds.Reject.Rests.Witness.Basic
/-! # The premises of the count at 17 of 25 can be met -/
noncomputable section
namespace LowerBounds.Reject.Rests.Witness
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Masked LowerBounds.Reject.Masked.Witness LowerBounds.Reject.Masked.Counts
open LowerBounds.Reject.Gauss (Vec negacyclic width65 Hard)
open scoped NNReal ENNReal

variable {T R n M : ℕ} {D : Type} [MeasurableSpace D]

/-- The even split of the replicated sharing. -/
def split (S : Sets 25 17) (h : Fin 17) (j : Fin (Fintype.card (Sets 25 (17 - 1)))) : ℝ :=
  even S (S.1.orderEmbOfFin S.2 h) ((Fintype.equivFin _).symm j)

theorem split_unit (S : Sets 25 17) (h : Fin 17) (J : Sets 25 (17 - 1)) :
    split S h ⬝ᵥ Even.unit 25 17 J = even S (S.1.orderEmbOfFin S.2 h) J := by simp [Even.unit, split]

theorem split_parts (S : Sets 25 17) : Parts (fun _ => 1) (miss S) (Even.unit 25 17) (split S) :=
  ⟨by ext j; simp only [Finset.sum_apply, split]; exact Even.sum_even (by norm_num) S _,
    fun J h hh => by rw [split_unit, Even.even_zero hh]⟩

theorem split_sum (S : Sets 25 17) (J : Sets 25 (17 - 1)) : ∑ h ∈ miss S J, split S h ⬝ᵥ Even.unit 25 17 J = 1 := by
  rw [← Even.sum_even (N := 25) (T := 17) (by norm_num) S J]
  simp only [split_unit]
  exact sum_subset (subset_univ _) fun h _ hh => Even.even_zero hh

theorem split_held (S : Sets 25 17) : Held (Even.unit 25 17) S (split S) := fun J h =>
  ⟨(split_parts S).2 J h, fun hJ => by simpa only [hJ, sum_singleton] using split_sum S J⟩

theorem split_factor (S : Sets 25 17) : factor (split S) ≤ 2 ^ 40 := by
  refine (factor_le (by norm_num) fun h => ?_).trans (show (2 : ℝ) ^ 25 ≤ _ by norm_num)
  refine le_trans (sum_le_card_nsmul _ _ 1 fun j _ => ?_) (by simpa using card_sets)
  have : 0 ≤ split S h j ∧ split S h j ≤ 1 := by
    simp only [split, even]; split_ifs
    · norm_num
    · exact ⟨by positivity, by rw [one_div]; exact Nat.cast_inv_le_one _⟩
  nlinarith [this.1, this.2]

/-- **Witness for the count.** For any data, ML-DSA-65 challenges and kinds, the replicated sharing among 25 parties meets every
premise of `Sixty` at the hard pair `(1.41, 6.3)`, and each set of 17 passes with a positive chance. -/
theorem witness_sixty (D : Type) [MeasurableSpace D] (data : Measure D) [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ)
    (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) (k : Sets 25 17 → Kind) :
    ∃ (M : ℕ) (a : Fin M → ℝ) (ψ : Sets 25 (17 - 1) → Fin M → ℝ) (P : Sets 25 17 → Model 17 11 256 M D)
      (v : Sets 25 17 → Fin 17 → Fin M → ℝ), Sharing a ψ ∧ Hard 1.41 6.3 ∧
      ∀ S, (P S).data = data ∧ (∀ d, (P S).chal d = negacyclic (c d)) ∧
        (Signs a ψ 6.3 1.41 S (P S) ∧ Held ψ S (v S) ∧ factor (v S) ≤ 2 ^ 40 ∧ Reads (P S) (v S) (k S)) ∧ 0 < (P S).pass := by
  have hS := Even.idle_ok (T := 17) data hm hc (fun _ : Fin (Fintype.card (Sets 25 (17 - 1))) => 1) 6.3 1.41
  choose g h1 h2 using fun S => cut_exists _ (Even.idle 17 data c (fun _ => 1) 6.3 1.41) (miss S) (Even.unit 25 17) (split S) 49
    (1 / 2 ^ 64) hS (Even.miss_nonempty (by norm_num) S) (split_parts S) (by positivity)
  exact ⟨_, _, _, fun S => cutTest (Even.idle 17 data c (fun _ => 1) 6.3 1.41) (split S) (g S), split, Even.sharing_unit,
    Gauss.hard_vertex, fun S => ⟨rfl, fun _ => rfl, ⟨⟨cutTest_ok hS _ _, rfl, rfl, fun _ => rfl, h1 S⟩, split_held S,
      split_factor S, reads_both hS (fun _ => rfl) _ _ _⟩, h2 S⟩⟩

/-- **Control: the proof must be key-free.** The test that always passes meets all other premises of `Sixty` at every set. -/
theorem control_shown (D : Type) [MeasurableSpace D] (data : Measure D) [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ)
    (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) (k : Sets 25 17 → Kind) :
    ∃ (M : ℕ) (a : Fin M → ℝ) (ψ : Sets 25 (17 - 1) → Fin M → ℝ) (P : Sets 25 17 → Model 17 11 256 M D)
      (v : Sets 25 17 → Fin 17 → Fin M → ℝ), Sharing a ψ ∧ Hard 1.41 6.3 ∧
      ∀ S, (P S).Ok 49 ∧ (P S).key = a ∧ (P S).width = width65 ∧ (∀ r, (P S).spread r = if r.val < 5 then 6.3 else 1.41) ∧
        Held ψ S (v S) ∧ factor (v S) ≤ 2 ^ 40 ∧ Reads (P S) (v S) (k S) ∧ (P S).pass = 1 := by
  obtain ⟨M, a, ψ, P, v, h1, h2, h3⟩ := witness_sixty D data c hm hc k
  refine ⟨M, a, ψ, fun S => { P S with acc := fun _ _ _ => 1 }, v, h1, h2, fun S => ?_⟩
  obtain ⟨-, ch, ⟨⟨ok, e, w, s, -⟩, hh, hf, -⟩, -⟩ := h3 S
  have ok' : Model.Ok ({ P S with acc := fun _ _ _ => 1 } : Model 17 11 256 M D) 49 :=
    ⟨ok.1, ok.2.1, measurable_const, fun _ _ _ => le_rfl, ok.2.2.2.2⟩
  exact ⟨ok', e, w, s, hh, hf, reads_blind (S := { P S with acc := fun _ _ _ => 1 }) ch (fun _ _ _ _ => rfl) _ _, pass_one ok' fun _ _ _ => rfl⟩

/-- **Witness for long rests.** The even split of the replicated sharing meets every premise of `SomeLong`. -/
theorem witness_long : ∃ (M : ℕ) (ψ : Sets 25 (17 - 1) → Fin M → ℝ) (v : Sets 25 17 → Fin 17 → Fin M → ℝ),
    (∀ J, ψ J ⬝ᵥ ψ J ≤ 1) ∧ (∀ S, Held ψ S (v S)) ∧ ∀ S J, 1 - 1 / 2 ^ 17 ≤ ∑ h ∈ miss S J, v S h ⬝ᵥ ψ J :=
  ⟨_, _, split, fun J => (Even.sharing_unit J).2, split_held, fun S J => by rw [split_sum]; norm_num⟩

/-- **Control: the rests must be held.** Rests that the coalitions of their signers do not see meet the other premises of
`SomeLong` with `F = 1` at every set. -/
theorem control_loose : ∃ (ψ : Sets 25 (17 - 1) → Fin 1 → ℝ) (v : Sets 25 17 → Fin 17 → Fin 1 → ℝ),
    (∀ J, ψ J ⬝ᵥ ψ J ≤ 1) ∧ (∀ S J h, miss S J = {h} → v S h ⬝ᵥ ψ J = 1) ∧
      (∀ S J, 1 - 1 / 2 ^ 17 ≤ ∑ h ∈ miss S J, v S h ⬝ᵥ ψ J) ∧ ∀ S, factor (v S) = 1 := by
  refine ⟨fun _ _ => 1, fun _ _ _ => 1, fun _ => by simp [dotProduct], fun _ _ _ _ => by simp [dotProduct], fun S J => ?_,
    fun _ => by simp [factor, dotProduct]⟩
  have : (1 : ℝ) ≤ #(miss S J) := by exact_mod_cast (Even.miss_nonempty (N := 25) (T := 17) (by norm_num) S J).card_pos
  simp only [dotProduct, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one]
  linarith [show (0 : ℝ) < 1 / 2 ^ 17 by positivity]

/-- **Control: the rests must share the key.** Held rests whose products with a coalition's direction do not sum to 1 have
`F = 1` at every set. -/
theorem control_unshared : ∃ (M : ℕ) (ψ : Sets 25 (17 - 1) → Fin M → ℝ) (v : Sets 25 17 → Fin 17 → Fin M → ℝ),
    (∀ J, ψ J ⬝ᵥ ψ J ≤ 1) ∧ (∀ S, Held ψ S (v S)) ∧ ∀ S, factor (v S) = 1 :=
  ⟨_, Even.unit 25 17, fun S h => Even.unit 25 17 (drop S h), fun J => (Even.sharing_unit J).2,
    fun S => held_of_dual S fun h J => by simp [Even.unit, Pi.single_apply, eq_comm], fun S => by simp [factor, Even.unit]⟩

end LowerBounds.Reject.Rests.Witness
