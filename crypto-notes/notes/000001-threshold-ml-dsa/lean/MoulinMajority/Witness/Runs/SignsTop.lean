import MoulinMajority.Witness.Runs.SignsAll
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

structure ReadyAt (g : Oracles) (key : KeyInfo) (z : Play (trio 1)) (d : Party (trio 1) → ℕ) (own : Party (trio 1) → ℕ × OutputShares)
    (p : Party (trio 1) → ReadyBatch) (D₀ : Transcript (trio 1)) : Prop where
  reached : Reached g z
  home : key.committee = 0
  stored : Stored z 0 key
  report : ∃ j, (j, key) ∈ z.2.1.reports
  met : z.2.1.attemptsSpent = 0
  loads : ∀ j, LoadsAt z.2.1 d own p D₀ j
  pool : ∀ j, (p j).key = key
  task : D₀.task = .batch univ key 4
  inj : Function.Injective d

end MoulinMajority.Witness
