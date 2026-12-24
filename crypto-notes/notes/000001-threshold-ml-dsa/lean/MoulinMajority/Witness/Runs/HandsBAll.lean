import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Proof.PostPut
import MoulinMajority.Witness.Runs.First
import MoulinMajority.Witness.Runs.Pass
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common

def keyReplies2 : ℕ → Broadcast (trio 2) := fun n => if n = 0 then
  { nonces := fun j => if j ∈ (trio 2).members 0 then .inl (numbered (Task.keygen 0 : Task (trio 2)) 0 j) else .inr 0 } else {}

theorem keyReplies2_nonce : ∀ j ∈ (trio 2).members 0, (keyReplies2 0).nonces j = .inl (numbered (Task.keygen 0 : Task (trio 2)) 0 j) ∧
    ∀ j' i, (keyReplies2 0).nonces j' = .inl i → i < #((trio 2).members 0) := by
  intro j hj
  refine ⟨by simp [keyReplies2, hj], fun j' i h => ?_⟩
  by_cases hj' : j' ∈ (trio 2).members 0
  · simp only [keyReplies2, if_true, hj', Sum.inl.injEq] at h
    subst h
    have hmem : j' ∈ ((Task.keygen 0 : Task (trio 2)).parties.sort (· ≤ ·)) := (mem_sort _).2 hj'
    have := List.idxOf_lt_length_of_mem hmem
    simp only [numbered, zero_add]
    rw [length_sort] at this; exact this
  · simp [keyReplies2, hj'] at h

end MoulinMajority.Witness
