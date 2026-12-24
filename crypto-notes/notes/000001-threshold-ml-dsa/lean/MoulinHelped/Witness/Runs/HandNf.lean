import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinHelped.Proof.PostPut
import MoulinHelped.Witness.Runs.ReadyAll
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

def T₀ : Table (trio 2) := fun _ _ => 0

def handReplies : ℕ → Broadcast (trio 2) := fun n => if n = 0 then { nonces := fun j => .inl (3 + j.val) } else {}

theorem handReplies_nonce : ∀ j, (handReplies 0).nonces j = .inl (3 + j.val) ∧
    ∀ j' i, (handReplies 0).nonces j' = .inl i → i < 9 := by
  intro j
  refine ⟨rfl, fun j' i h => ?_⟩
  simp only [handReplies, if_true, Sum.inl.injEq] at h
  subst h; have := j'.2; simp [trio] at this ⊢; omega

end MoulinHelped.Witness
