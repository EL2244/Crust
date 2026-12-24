import MoulinMajority.Witness.Runs.CalmOf
import MoulinMajority.Witness.Runs.KeyAll
import MoulinMajority.Witness.Runs.OwnAt
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup}

theorem calm_of_first (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G) (hC : G.corrupt = ∅) (hnew : t.receivers = ∅)
    {N : ℕ} (κ : Party G → PrepResult G) (hd : ∀ j ∈ t.parties, after t j (L t T δ r N) = .done (κ j))
    (hmin : ∀ n < N, ∀ j ∈ t.parties, ∀ κ', after t j (L t T δ r n) ≠ .done κ') (hk : t.slots = 0 := by first | rfl | assumption) :
    Calm t T δ r N :=
  calm_of_done t T δ r hnew κ hd hmin fun _ _ _ _ _ _ hm => entry_early t T δ r hC hm

theorem KeyEarly.of {T : Table (trio 1)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 1)} {N : ℕ} {κ : Party (trio 1) → PrepResult (trio 1)}
    (dith : ∀ row : Row, δ row ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither row).support) (long : 1 < N)
    (done : ∀ j, after (.keygen 0) j (L (.keygen 0) T δ r N) = .done (κ j))
    (first : ∀ n < N, ∀ j κ', after (.keygen 0) j (L (.keygen 0) T δ r n) ≠ .done κ')
    (nonce : ∀ j, (r 0).nonces j = .inl j.val ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < 3) : KeyEarly T δ r N κ :=
  ⟨dith, long, calm_of_first _ T δ r rfl rfl κ (fun j _ => done j) (fun n hn j _ => first n hn j), done, nonce⟩
end MoulinMajority.Witness
