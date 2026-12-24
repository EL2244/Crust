import MoulinHelped.Witness.Runs.RestJoin
import MoulinHelped.Witness.Runs.RestReady
import MoulinHelped.Witness.Runs.RestWave
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common

theorem wave_values_fits (hk : KeyFits) : ∃ (g : Oracles) (key : KeyInfo) (z : Play (trio 1))
    (d : Party (trio 1) → ℕ) (own : Party (trio 1) → ℕ × OutputShares) (p : Party (trio 1) → ReadyBatch) (D₀ : Transcript (trio 1))
    (ts : List ℕ) (m : Bytes), ReadyAt g key z d own p D₀ ∧ ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ 3 * ts.length ≤ 32 ∧
    (∀ j, ∀ τ ∈ ts, (p j).image τ ≠ none) ∧ ∀ j, WaveGo g own p D₀ ts m j :=
  wave_values_of (ready_shown_of hk) wave_goes
end MoulinHelped.Witness
