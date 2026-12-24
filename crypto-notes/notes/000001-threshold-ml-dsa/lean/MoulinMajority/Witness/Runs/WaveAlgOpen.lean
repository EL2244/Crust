import MoulinMajority.Witness.Runs.BatchNfSigns
import MoulinMajority.Witness.Runs.RestTop
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

theorem wave_values : ∃ (g : Oracles) (key : KeyInfo) (z : Play (trio 1)) (d : Party (trio 1) → ℕ)
    (own : Party (trio 1) → ℕ × OutputShares) (p : Party (trio 1) → ReadyBatch) (D₀ : Transcript (trio 1)) (ts : List ℕ) (m : Bytes),
    ReadyAt g key z d own p D₀ ∧ ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ 3 * ts.length ≤ 32 ∧
    (∀ j, ∀ τ ∈ ts, (p j).image τ ≠ none) ∧ ∀ j, WaveGo g own p D₀ ts m j := by
  exact wave_values_fits fun he hl => key_fitsN pins he hl

end MoulinMajority.Witness
