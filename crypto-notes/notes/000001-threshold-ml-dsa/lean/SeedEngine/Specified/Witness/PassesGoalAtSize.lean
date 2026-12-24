import SeedEngine.Specified.Witness.PassesAtSize
import SeedEngine.Specified.Witness.PassesGoalMet
/-! # These numbers for the program of a link, in both forms -/
noncomputable section
namespace SeedEngine.Specified.Witness.Size
open Finset Function Classical Common SeedEngine.Witness
open Setup.Setting (Serves)
open Streaming

variable (Z : SeedEngine.Witness.Sizes) (pick : Fin Z.N → Bool) [few : Fact (Z.N ≤ 31)] (j₀ : Fin Z.N)

theorem asks_le : ((program Z pick).last + 2) * labels (G Z) 0 ≤ 2 ^ 52 := by
  have n : Fintype.card (G Z).H ≤ 31 := (Fintype.card_fin _).trans_le few.out
  have a : (program Z pick).last + 2 ≤ 2 ^ 20 := by
    refine le_trans ?_ (calls_le Z pick ⟨0, by have := Z.many; omega⟩)
    have (a b b' c d : ℕ) : a + 2 ≤ 2 + b + b' + (a + 1) * ((c + 1) * (2 + d)) := by
      have := Nat.le_mul_of_pos_right (a + 1) (show 0 < (c + 1) * (2 + d) by positivity)
      omega
    exact this ..
  have b : Fintype.card (G Z).Sets ≤ 2 ^ 31 := (Fintype.card_subtype_le _).trans
    (Fintype.card_finset.trans_le (Nat.pow_le_pow_right two_pos ((Fintype.card_fin _).trans_le few.out)))
  have c : Fintype.card (Sym2 (G Z).H) ≤ 496 := Sym2.card.trans_le (Nat.choose_le_choose 2 (show _ ≤ 32 by omega))
  have d : labels (G Z) 0 ≤ 2 ^ 31 + 31 ^ 2 + 31 * 496 + (0 + 1) * (496 + 0) := by
    unfold labels
    gcongr
    exact le_rfl
  exact (Nat.mul_le_mul a d).trans (by norm_num)

variable (S : Streaming (hashing Z))

/-- On the set-up of the designs with one run for each of 31 parties. -/
def GoalMet : Prop := ∀ h₁ h₂ h₃, ∃ (T : Serves (G Z) S.short (setUp S 31 h₁ h₂ h₃)) (τ : _), T.fits τ ∧
  InGoal T (profile Z pick) (matching Z pick) (intake Z) (honestPlan Z pick j₀) (strings Z pick) τ id sizes caps (2 ^ 126) (2 ^ 120) (2 ^ 20)

set_option exponentiation.threshold 300 in
theorem goalMet (k : GyreHelped.Links.Key ≃ S.Key) (pages : ∀ l, ∑ i, (S.reach l).count i ≤ 2 ^ 22)
    (met : ∀ {P : Setup.Setting}, P.Ok → Met S P (profile Z pick) (matching Z pick) sizes caps (2 ^ 126) (2 ^ 120)) : GoalMet Z pick j₀ S := by
  intro h₁ h₂ h₃
  obtain ⟨a, ⟨T, τ, fit⟩, -, names, -⟩ := ready S 31 h₁ h₂ h₃ k
  obtain ⟨j, -, hj⟩ := exists_mem_notMem_of_card_lt_card (s := Z.corrupt) (t := univ) (by
    have := (card_le_card Z.within).trans_eq Z.plus.2
    have := Z.many
    rw [card_univ, Fintype.card_fin]; omega)
  exact ⟨T, τ, fit, (met a).inGoal (plan_fits Z pick (coins Z) (expand Z) (Classical.arbitrary _) j₀)
    (never Z pick (coins Z) (expand Z) (Classical.arbitrary _) j₀) (wraps_coded (G := G Z) ofNumber_asNumber fun _ => rfl) fit (Set.injOn_id _)
    ((small Z pick j₀).trans (ENNReal.ofReal_le_ofReal (by norm_num))) ⟨mem_univ j, hj⟩ names (asks_le Z pick) (counted pages)⟩

/-- **In the form with Keccak** the honest run passes in the ideal world but for `2⁻¹¹⁹`, among up to 31 holders. Counter mode costs nothing here, so the
right side of `Whole` is at most `2⁻¹¹⁸` for the event that the run fails. -/
theorem keccak_goal : GoalMet Z pick j₀ (keccak Z pick) ∧ ∀ P F₀, (keccakForm Z pick P F₀).squares {(G Z).plus} (2 ^ 20) = 0 :=
  ⟨goalMet Z pick j₀ _ (.refl _) (fun l => by
    rcases l with (_ | _ | _ | _ | _) | (_ | _) <;> first | exact Nat.zero_le _ | (simp only [sum_const, card_univ, Fintype.card_fin]; decide))
    (met Z pick _ (keccak_reads Z pick _) (keccak_timed Z pick _) fun _ => le_rfl),
    fun P F₀ => (squares_le Z pick P 1 (Classical.arbitrary _) F₀ _).2⟩

/-- **So in the form with AES.** The right side of `Whole` is at most `2⁻⁶⁰` for this one batch. -/
theorem aes_goal : GoalMet Z pick j₀ (aes Z pick) ∧
    ∀ P enc F₀, 1 / 2 ^ 118 + 2 * (aesForm Z pick P enc F₀).squares {(G Z).plus} (2 ^ 20) ≤ 1 / 2 ^ 60 :=
  ⟨goalMet Z pick j₀ _ (.refl _) (fun l => by rcases l with (_ | _ | _ | _ | _) | (_ | _) <;> exact Nat.zero_le _)
    (met Z pick _ (aes_reads Z pick _) (aes_timed Z pick _) fun _ => Nat.zero_le _), fun P enc F₀ => by
      have := (squares_le Z pick P enc F₀ (Classical.arbitrary _) (2 ^ 20)).1
      push_cast at this
      linarith⟩

end SeedEngine.Specified.Witness.Size
