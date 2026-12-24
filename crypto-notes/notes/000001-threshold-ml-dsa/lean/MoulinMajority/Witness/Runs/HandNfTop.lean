import MoulinMajority.Witness.Runs.BatchNfKeep
import MoulinMajority.Witness.Runs.HandNfM
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

theorem hand_nofail_of (hpass : ∀ g key xs w s, KeysAt2 g key xs w s → ∀ y ∈ w.committed, y.2 = 0) :
    ∀ g key xs w s, KeysAt2 g key xs w s → ∃ (T : Table (trio 2)) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 2)),
      (∀ row : Row, δ row ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither row).support) ∧
      (∀ j, (r 0).nonces j = .inl (3 + j.val) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < 9) ∧
      ∀ κ : Party (trio 2) → PrepResult (trio 2), (∀ j, after (th key) j (L (th key) T δ r 3) = .done (κ j)) →
        HandNoFail g key T δ r κ w s := by
  intro g key xs w s hk
  obtain ⟨δ, hδ⟩ := exists_dith
  exact ⟨T₀, δ, handReplies, hδ, handReplies_nonce, fun κ hκ =>
    nofail_zero' δ κ hκ (passed_zero (hpass g key xs w s hk) _)⟩
end MoulinMajority.Witness
