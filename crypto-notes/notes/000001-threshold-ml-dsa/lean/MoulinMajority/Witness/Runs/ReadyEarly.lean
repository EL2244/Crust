import MoulinMajority.Witness.Runs.First2
import MoulinMajority.Witness.Runs.ReadyAll
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common

theorem BatchEarly.of (planned : Planned) {key : KeyInfo} (hkey : key.committee = 0) {T : Table (trio 1)} {δ : Row → ℕ → Pair}
    {r : ℕ → Broadcast (trio 1)} (dith : ∀ row : Row, δ row ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither row).support)
    (nonce : ∀ j, (r 0).nonces j = .inl (3 + j.val) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < 6)
    (haud : #(r 2).audited = (tb key).attempts ∧ (r 2).audited ⊆ range (2 * (tb key).attempts))
    (hb : ¬ Find.Bad (tb key) (Find.totals (tb key) (own' (tb key) T δ))) : ∃ N κ, BatchEarly key T δ r N κ := by
  have hon : (trio 1).members key.committee = univ := by rw [hkey]; exact trio_on_zero
  have hok : (tb key).Ok := by
    refine ⟨by show univ ⊆ (trio 1).members key.committee; rw [hon], univ_nonempty_iff.2 ⟨⟨0, by simp [trio]⟩⟩, ?_, ?_⟩
    · show (trio 1).threshold key.committee ≤ #(univ : Finset (Party (trio 1))); rw [Finset.card_fin]; rfl
    · show 4 ≤ 4 ∧ 4 ≤ 32 ∧ 4 ∣ 4 ∧ (0 = 0 ∧ 0 = 0 ∨ _); exact ⟨le_rfl, by norm_num, dvd_rfl, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨N, κ, h1, -, hcalm, hd, -⟩ := batch_early planned (trio_ok 1) rfl (tb key) hok (show 0 < 4 by norm_num) rfl T δ r haud hb
  exact ⟨N, fun _ => κ, ⟨dith, h1, hcalm, fun j => hd j (mem_univ _), nonce⟩⟩
end MoulinMajority.Witness
