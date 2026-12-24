import MoulinMajority.Witness.Runs.SignsWave
import MoulinMajority.Witness.Runs.WaveLock
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

def waveQ₀ (g : Oracles) (p : Party (trio 1) → ReadyBatch) (D₀ : Transcript (trio 1)) (ts : List ℕ) (m : Bytes) (j : Party (trio 1)) :
    PostCommit (trio 1) (Option ReadyBatch) := waveQ D₀.task j (p j) ts m (muAt g (p j) m)

theorem waveQ₀_fly (g : Oracles) (p : Party (trio 1) → ReadyBatch) (D₀ : Transcript (trio 1)) (ts : List ℕ) (m : Bytes) (j : Party (trio 1)) :
    ∃ f k, waveQ₀ g p D₀ ts m j = .send f k ∧ f.echo = D₀.task.parties ∧ ∀ o, (f.body o).entry = 0 := by
  obtain ⟨k, hq, hk⟩ := signing_start D₀.task j (p j) ts m
  obtain ⟨f, k', hf, he, hen⟩ := hk (muAt g (p j) m)
  exact ⟨f, k', by unfold waveQ₀ waveQ; rw [hq]; exact hf, he, hen⟩

theorem lrunW_log {G : Setup} (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (no : Party G → ℕ)
    (D₀ : Transcript G) (q₀ : Party G → PostCommit G (Option ReadyBatch)) (j : Party G) :
    ∀ n, (∀ m ≤ n, ∃ f k, lqW g t S own q₀ m j = .send f k) → (lrunW g t S own no D₀ q₀ n j).log.length = n + 1
  | 0, h => by
    obtain ⟨f, k, hf⟩ := h 0 le_rfl
    simp [lrunW, hf, settleRun]
  | n + 1, h => by
    obtain ⟨f, k, hf⟩ := h (n + 1) le_rfl
    have ih := lrunW_log g t S own no D₀ q₀ j n fun m hm => h m (by omega)
    simp only [lrunW, hf, settleRun, List.length_cons]
    rw [ih]

end MoulinMajority.Witness
