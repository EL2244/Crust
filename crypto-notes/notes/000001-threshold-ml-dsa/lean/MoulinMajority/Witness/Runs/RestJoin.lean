import MoulinMajority.Witness.Runs.RestCoin
import MoulinMajority.Witness.Runs.RestKey
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

theorem wave_values_of (hr : ReadyShown) (hw : WaveGoes) : ∃ (g : Oracles) (key : KeyInfo) (z : Play (trio 1))
    (d : Party (trio 1) → ℕ) (own : Party (trio 1) → ℕ × OutputShares) (p : Party (trio 1) → ReadyBatch) (D₀ : Transcript (trio 1))
    (ts : List ℕ) (m : Bytes), ReadyAt g key z d own p D₀ ∧ ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ 3 * ts.length ≤ 32 ∧
    (∀ j, ∀ τ ∈ ts, (p j).image τ ≠ none) ∧ ∀ j, WaveGo g own p D₀ ts m j := by
  obtain ⟨T, δ, r, N, κ, wd, M, key, he, hl⟩ := key_at_table
  obtain ⟨T', δ', N', κ', hbe, htold, X, C, hX, hC, h0, hj⟩ := batch_coins key hl.home
  obtain ⟨z, d, own, p, D₀, hat, hown⟩ := hr he hl hbe
  refine ⟨Chain.table, key, z, d, own, p, D₀, [0], [], hat, by simp, by simp, by simp, fun j τ hτ => ?_,
    hw _ key own p D₀ _ [] (fun _ => rfl) hat.task (fun j => (hown j).1)
      ⟨X, C, fun j => ((hown j).2 0).1.trans (hX j), fun j => ((hown j).2 0).2.1.trans (hC j), h0, hj⟩⟩
  obtain rfl := List.mem_singleton.1 hτ
  exact ((hown j).2 0).2.2 (htold j)
end MoulinMajority.Witness
