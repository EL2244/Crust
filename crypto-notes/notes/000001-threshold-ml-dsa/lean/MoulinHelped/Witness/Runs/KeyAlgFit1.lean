import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Witness.Runs.KeyVal
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common

theorem mk0_seats : ∀ b, ∀ j ∈ mk0.parties, j ∈ mk0.dealtTo b := by
  intro b j _
  have hold : mk0.parties = univ := trio_on_zero
  cases b
  · show j ∈ mk0.dealers
    have hh : mk0.holders = univ := hold
    simp only [Task.dealers, hh, Fin.sort_univ]
    rw [List.take_of_length_le (by simp [Task.f, trio])]
    exact List.mem_finRange j
  · show j ∈ (if mk0.receivers = ∅ then mk0.parties else mk0.receivers).sort (· ≤ ·)
    rw [if_pos (show mk0.receivers = ∅ from rfl), hold, Fin.sort_univ]; exact List.mem_finRange j

end MoulinHelped.Witness
