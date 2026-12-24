import MoulinHelped.Witness.Runs.HandsCalm
import MoulinHelped.Witness.Runs.HandsKeys2
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common

theorem make_ok_trio2 : (Task.keygen 0 : Task (trio 2)).Ok :=
  ⟨subset_rfl, ⟨⟨0, by decide⟩, by decide⟩, by show (trio 2).threshold 0 ≤ #((trio 2).members 0); rw [trio2_card]; rfl, trivial⟩

theorem keysAt2_of (hP : Pins) {g : Oracles} {T : Table (trio 2)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 2)} {N : ℕ}
    {κ : Party (trio 2) → PrepResult (trio 2)} {wd : Party (trio 2) → Vals} {M : ℕ} {key : KeyInfo}
    (he : KeyEarlyOn 0 T δ r N κ) (hl : KeyLateOn g 0 T δ r N κ wd M key) :
    ∃ xs w s, KeysAt2 g key xs w s := by
  obtain ⟨xs, w, s, hp, hlen, hruns, htab, hst, -, hpz⟩ := keys_state_on hP rfl make_ok_trio2 (by rw [trio2_card]; decide)
    (by decide) he hl
  exact ⟨xs, w, s, ⟨hp, by rw [hlen, trio2_card], hruns, htab, hl.home, hst, hpz⟩⟩

theorem hands_from (hP : Pins)
    (hk : ∃ (g : Oracles) (T : Table (trio 2)) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 2)) (N : ℕ)
      (κ : Party (trio 2) → PrepResult (trio 2)) (wd : Party (trio 2) → Vals) (M : ℕ) (key : KeyInfo),
      KeyEarlyOn 0 T δ r N κ ∧ KeyLateOn g 0 T δ r N κ wd M key)
    (hh : ∀ g key xs w s, KeysAt2 g key xs w s → ∃ (T : Table (trio 2)) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 2)),
      (∀ row : Row, δ row ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither row).support) ∧
      (∀ j, (r 0).nonces j = .inl (3 + j.val) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < 9) ∧
      ∀ κ : Party (trio 2) → PrepResult (trio 2), (∀ j, after (th key) j (L (th key) T δ r 3) = .done (κ j)) →
        ∀ w', HandStores g key w' { s with runs := s.runs ++ ((univ.sort (· ≤ ·)).map
          (handRun0 T δ r ((trio 2).members 0) key 1 w.committed (3 - 1) κ s)) }) : Hands := by
  obtain ⟨g, T, δ, r, N, κ, wd, M, key, he, hl⟩ := hk
  obtain ⟨xs, w, s, hks⟩ := keysAt2_of hP he hl
  obtain ⟨T', δ', r', hδ', hr', hst⟩ := hh g key xs w s hks
  obtain ⟨κ', hκ'⟩ := hand_early key T' δ' r' hδ' hr'
  exact hands_of hP ⟨g, key, xs, w, s, T', δ', r', 3, κ', hks, hκ', hst κ' hκ'.done⟩
end MoulinHelped.Witness
