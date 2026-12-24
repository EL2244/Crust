-- Counterpart under static corruption: `MoulinHelped.Proof.Programs.HelpMove`.
import MoulinHelped.Adaptive.Static.Proof.Programs.HelpDefs
import MoulinHelped.Adaptive.Static.Proof.Programs.LawBFib
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Prog
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)

variable {r : Row} {y : MoulinMajority.Vals} {g o : ℕ → Moulin.Fp} {Fr : Bool → ℕ → Prop} {base : Dealt}

theorem merge_moveM_false (hF : ∀ n < 30984, Fr false n) (b b' : SpaceM) (x : Fresh) (n : ℕ) :
    mergeWith Fr base (moveM r g o b b' x) false n =
      if FlipM r g o b b' n then -mergeWith Fr base x false n else mergeWith Fr base x false n := by
  by_cases hf : FlipM r g o b b' n
  · have hn : n < 30984 := by obtain ⟨w, w', h1, -, -⟩ := hf; exact wantM_lt h1
    have hn2 : n < 2 ^ 22 := by omega
    simp only [mergeWith, if_pos (hF n hn), nth, dif_pos hn2, moveM, if_true, if_pos hf]
  · rw [if_neg hf]
    unfold mergeWith
    split_ifs with hF'
    · simp only [nth]; split_ifs with hn2
      · simp only [moveM, if_true, if_neg hf]
      · rfl
    · rfl
theorem merge_moveM_true {k : ℕ} (hF : Fr true k) (hk' : k < 33) (b b' : SpaceM) (x : Fresh) :
    mergeWith Fr base (moveM r g o b b' x) true k = mergeWith Fr base x true k + shiftM b b' k := by
  have hk : k < 2 ^ 22 := by omega
  simp only [mergeWith, if_pos hF, nth, dif_pos hk, moveM, Bool.true_eq_false, if_false, if_neg (show ¬ (33 ≤ k ∧ k < 5665) by omega)]
theorem merge_moveM_cube {j : ℕ} (hF : Fr true (33 + j)) (hj : j < 5632) (b b' : SpaceM) (x : Fresh) :
    mergeWith Fr base (moveM r g o b b' x) true (33 + j) = omega ^ (want3 b' j - want3 b j).val * mergeWith Fr base x true (33 + j) := by
  have hk : 33 + j < 2 ^ 22 := by omega
  simp only [mergeWith, if_pos hF, nth, dif_pos hk, moveM, Bool.true_eq_false, if_false,
    if_pos (show 33 ≤ 33 + j ∧ 33 + j < 5665 by omega), Nat.add_sub_cancel_left]
theorem bitM_moveM (hF : ∀ n < 30984, Fr false n) {x : Fresh} (hR : Rooted y (mergeWith Fr base x)) (b b' : SpaceM)
    (n : ℕ) : bitM y (mergeWith Fr base (moveM r g o b b' x)) n =
      if FlipM r g o b b' n then !bitM y (mergeWith Fr base x) n else bitM y (mergeWith Fr base x) n := by
  unfold bitM
  show decide ((sqrtLow (y n).1)⁻¹ * mergeWith Fr base (moveM r g o b b' x) false n = 1) = _
  rw [merge_moveM_false hF]
  split_ifs with hf
  · have hn : n < 30984 := by obtain ⟨w, w', h1, -, -⟩ := hf; exact wantM_lt h1
    have hu := progSignAt_unit (hR n hn).1 (hR n hn).2
    have := isOne_neg hu
    simp only [isOne, progSignAt] at this
    rw [mul_neg]; exact this
  · rfl
end MoulinHelped.Adaptive.Prog
