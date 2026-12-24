import MoulinHelped.Adaptive.Proof.PackedShift
import MoulinHelped.Adaptive.Proof.PackedSolveSays
/-! # The linear system of the patch has a solution in a packed batch -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Patch
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Packed
variable {G : Setup} {D : Finset (Party G)} {j : Party G} {X : Scene G} {total : OutputShares}

/-- The move that is written out solves the system. -/
theorem solves_packed (H : Due D j X) (hp : X.d.task.slots ≠ 0) (hR : Reach X total) :
    Solves D j X.crew X.d X.κ total (Solve.solution X.d.task X.d.reply total) := by
  let := Bad.of D
  have hX := H.packed hp; have hK := H.known hp
  have tries := Scene.triesK hX
  have told (τ : ℕ) : (X.κ.revealed τ).isSome = (Packed.coinOf X.d.task X.d.reply τ).isSome := by rw [hX.out]; exact Option.isSome_map
  have r1 (z k) (h : Solve.sizeP X.d.task X.d.reply z ≤ k) : (total z k).1 = 0 := by
    rw [hR z]
    refine if_neg (not_lt.2 (le_trans (le_of_eq ?_) h))
    unfold size; rw [if_neg tries]
    cases z <;> simp only [Solve.sizeP, told] <;> first | rfl | (split_ifs <;> rfl)
  have r2 (z k) (h : ¬ (∃ τ, z = .nonce τ ∧ (Packed.coinOf X.d.task X.d.reply τ).isSome ∧ k < 2816))
      (h' : ¬ (z = .macKeys ∧ k < X.d.task.macCount.2)) : (total z k).2 = 0 := by
    rw [hR z]
    refine if_neg fun lt => h ?_
    unfold size at lt; rw [if_neg tries] at lt
    cases z <;> simp only [told] at lt
    case nonce τ =>
      split_ifs at lt with c
      exacts [⟨τ, rfl, c, lt⟩, absurd lt (Nat.not_lt_zero _)]
    case macKeys => exact absurd ⟨rfl, lt⟩ h'
    all_goals first | exact absurd lt (Nat.not_lt_zero _) | (split_ifs at lt <;> exact absurd lt (Nat.not_lt_zero _))
  intro i hi T e
  have move := shift_points H hp T (Solve.solution X.d.task X.d.reply total) e hi
  have plain := (move false).2 (Redraw.mem_seats.2 (mem_sdiff.1 hi).1)
  rw [bendK_false _ rfl, add_zero] at plain
  have kept : points X.d.task i (holds D X.crew X.d (T + shift D j X.d (Solve.solution X.d.task X.d.reply total)) e i) true =
      points X.d.task i (holds D X.crew X.d T e i) true + (if i ∈ X.d.task.holders then
        zeroOn D X.d.task.committee i - zeroOn (insert j D) X.d.task.committee i else 0) • Solve.solution X.d.task X.d.reply total true := by
    split_ifs with hW
    · rw [(move true).2 (Redraw.mem_seats.2 hW), bendK_true, Solve.kept_cut]
    · have zero (o : PartyState G) : points X.d.task i o true = 0 := if_neg (mt Redraw.mem_seats.1 hW)
      rw [zero, zero, zero_smul, add_zero]
  refine ⟨fun n => ?_, ?_, fun hW => ?_⟩
  · rw [speech_at H hp, speech_at H hp]; exact Solve.entry_move hK.sized hK.shaped hX.goes plain kept n
  · rw [speech_at H hp, speech_at H hp]; exact Solve.audit_move hK.sized hX.goes kept hp
  · rw [if_pos hW] at kept
    rw [hX.out]; exact Solve.out_move hK.sized hK.shaped hX.goes plain kept r1 r2
theorem solvablePacked : SolvablePacked := fun _ _ _ _ _ H hp hR => by
  rw [delta, if_neg hp]; exact solves_packed H hp hR
end MoulinHelped.Adaptive.Patch
