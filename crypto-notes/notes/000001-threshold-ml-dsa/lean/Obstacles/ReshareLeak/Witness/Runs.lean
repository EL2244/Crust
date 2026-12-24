import Obstacles.ReshareLeak.Main

/-! # The premises can be met: one run of the attack that passes and one that fails, and both parities -/

namespace ReshareLeak

/-- Party 1's pad is in the upper half, and the run passes. -/
theorem run_that_passes :
    let d₁ : Dealer := ⟨7, 11, 13, 6000000⟩
    let d₂ : Dealer := ⟨10, 6570576, 0, 5⟩
    d₂.point 3 = (half + P / 2 - d₁.word) % q ∧ verdict recvFaulty d₁ d₂ (aimedWord (P / 2) d₂) = .passed := by
  decide

/-- Party 1's pad is in the lower half, and the run fails. -/
theorem run_that_fails :
    let d₁ : Dealer := ⟨7, 11, 13, 1000000⟩
    let d₂ : Dealer := ⟨10, 3190159, 0, 5⟩
    d₂.point 3 = (half + P / 2 - d₁.word) % q ∧ verdict recvFaulty d₁ d₂ (aimedWord (P / 2) d₂) = .failed := by
  decide

/-- With one pad in the upper half, the keys 4 and 3 fall on opposite sides of the adversary's rule. -/
theorem both_parities :
    let d₁ : Dealer := ⟨7, 11, 13, 6000000⟩
    (2 * d₁.share - 10 - 4) % q = 0 ∧ half ≤ padLessHalfKey d₁.view 10 ∧
      (2 * d₁.share - 11 - 3) % q = 0 ∧ ¬ half ≤ padLessHalfKey d₁.view 11 := by
  decide

/-- A step that ignores the pads moves with the word and refuses nothing, yet parts two worlds. So an affine receive
must also be right on honest sums. -/
theorem blind_step_parts_worlds : PartsTwoWorlds fun _ x => some (x % q) :=
  ⟨⟨0, 0, 0, 0⟩, ⟨1, 2, -1, 1⟩, ⟨0, 0, 0, 0⟩, 0, by simp only [Dealer.Valid]; decide⟩

/-- A step that agrees with an affine receive on what a receiver can meet is affine. -/
theorem affine_of_agrees {recv recv' : ℤ → ℤ → Option ℤ} (h : Affine recv)
    (e : ∀ pads x, Legal pads x → recv' pads x = recv pads x) : Affine recv' where
  residue pads x p l := e pads x l ▸ h.residue pads x p l
  honest d₁ d₂ v₁ v₂ := by
    have w₁ := word_range d₁
    have w₂ := word_range d₂
    have l : Legal (d₁.pad + d₂.pad) (honestSum d₁ d₂) := by
      simp only [Legal, honestSum, Dealer.Valid, P_eq, q_eq] at *; omega
    have := h.honest d₁ d₂ v₁ v₂
    unfold verdict at this ⊢
    rwa [e _ _ l]
  moves pads x x' p p' l l' := e pads x l ▸ e pads x' l' ▸ h.moves pads x x' p p' l l'
  refusal pads pads' x l l' := e pads x l ▸ e pads' x l' ▸ h.refusal pads pads' x l l'

/-- Three steps that agree with the repair on what a receiver can meet are affine: the repair on a word that is first
read modulo `P`, the faulty step behind the test of the repair, and the late test at a bound that no word below `P`
reaches. -/
theorem harmless_steps_are_affine :
    Affine (fun pads x => recvFixed 2 pads (x % P)) ∧
      Affine (fun pads x => if 2 * q ≤ x then none else recvFaulty pads x) ∧ Affine (recvLate 1966081) := by
  refine ⟨affine_of_agrees (fixed_is_affine 2 (le_refl _)) fun pads x l => ?_,
    affine_of_agrees (fixed_is_affine 2 (le_refl _)) fun pads x l => ?_,
    affine_of_agrees (fixed_is_affine 1966081 (by decide)) fun pads x l => ?_⟩
  · rw [Int.emod_eq_of_lt l.2.2.1 l.2.2.2]
  · unfold recvFixed
    split_ifs with h
    · rfl
    · apply recvFaulty_low <;> simp only [Legal, P_eq, q_eq] at * <;> omega
  · simp only [Legal, P_eq, q_eq] at l
    unfold recvLate recvFixed
    rw [if_neg (by rw [q_eq]; omega), if_neg (by rw [q_eq]; omega)]

end ReshareLeak
