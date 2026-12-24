import ExactSeeds.SlotBatch.MainRuns
import ExactSeeds.SlotBatch.Played
/-! # The game with a cap on started names can be won -/
noncomputable section
namespace ExactSeeds.SlotBatch.Witness.Join
open Classical Finset Function Common Joined Suite
open SlotRuns (Engine)

/-- **Control:** the forger of `KeysWin` also wins the game with many keys under a cap of one started name. -/
theorem wins_once : ∀ lever brief again : Bool, ∃ Γ, Wide Γ ∧ ∀ expandA : Rho → Mat, ∃ (G : Engine Γ) (S : Suite Γ G),
    S.Full expandA lever brief again ∧ ∀ (H : Bytes → Out) (C : Finset G.H) (U : SeedEngine.Sets G.H Γ.f) cap strong, C ⊆ U.1 →
    S.Moved expandA C U (Engine.least brief) ∧ ∃ B : (S.under C U).Forger, Suite.Keeps B fewKeys fewUnder ∧ 1 - 1 / 2 ^ 68 ≤ gameRuns (S := S.under C U) H C 1 cap strong B := by
  intro lever brief again
  obtain ⟨Γ, wide, h⟩ := keysWin lever brief again
  refine ⟨Γ, wide, fun e => ?_⟩
  obtain ⟨G, S, full, h⟩ := h e
  refine ⟨G, S, full, fun H C U cap strong sub => ?_⟩
  obtain ⟨mv, B, keeps, one, win⟩ := h H C U cap strong sub
  have few : #C < #(univ : Finset G.H) := by
    have a := (card_le_card sub).trans_eq U.2
    have b := wide.1.2.2.2.1
    have c : #(univ : Finset G.H) = Γ.N := by rw [card_univ]; exact Fintype.card_fin _
    have d := wide.1.1
    omega
  obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card few
  refine ⟨mv, B, keeps, win.trans_eq ?_⟩
  unfold gameRuns Suite.game
  rw [(oneCap H Γ _ (S.under C U) C 1 cap strong i hi).1 B (by
    convert one i using 2
    rename_i x
    rcases x with _ | a
    · rfl
    · cases a <;> rfl)]
end ExactSeeds.SlotBatch.Witness.Join
