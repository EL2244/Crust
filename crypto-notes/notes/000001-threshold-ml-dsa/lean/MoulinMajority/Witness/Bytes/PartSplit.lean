import Shared.Games.Base.Mean
import MoulinMajority.Witness.Bytes.Spec
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Approvals

theorem split : Split := by
  intro G level o s
  simp [lost, parts, Bool.or_assoc]

theorem ex_lt_five (P : ℕ → Prop) : (∃ i < 5, P i) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 ∨ P 4 := by
  constructor
  · rintro ⟨i, hi, h⟩
    interval_cases i <;> simp_all
  · rintro (h | h | h | h | h) <;> exact ⟨_, by norm_num, h⟩

theorem misled_split : MisledSplit := by
  intro G level y
  obtain ⟨key, p, l, missed⟩ := y
  simp only [BlameFails, misled, ex_lt_five, and_or_left, or_assoc]
end MoulinMajority.OnBytes.Witness
