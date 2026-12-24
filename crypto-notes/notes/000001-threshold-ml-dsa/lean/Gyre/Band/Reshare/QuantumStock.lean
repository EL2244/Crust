import Gyre.Band.Reshare.Statement
import Gyre.Band.Engine.QuantumStock
/-! # Wide masks and resharing: the bound against a quantum adversary, with named circuits

These are the claims of `Gyre.Engine.Statement.QuantumStock`, with its limits: private random oracles in the circuits, and ideal links. -/
noncomputable section
namespace Gyre.Band.Reshare
open Common Classical Gyre.Reshare Quantum
open Gyre.Engine (Setup perMove ByForgers)
open Gyre.Band.Engine (band stockLayer)
open scoped BigOperators

def QuantumToStock : Prop := ∀ (p : Setup) H E (A : Attacker Unit (Move p) (fun _ => List Fq) (Name p × Bytes × Sig))
  (NG N a q d h M L : ℕ), A.Caps hashes 1 q d h → Law.Calls driving (A.shadow ()) a → Sends hashes A.shadow M → 6 ≤ L →
  ByForgers H E L A (bandLayer H E · N) (stockLayer H E L) false ((World.plain H E).Pr (Gyre.Reshare.game band H E NG N (A.shadow ())))
    (NG * ((𝔼 rho, min 1 (N * (irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299) +
      (8 * d * q + 2 * (h + p.T * a)) * luck p) NG N q d (perMove p * (M + 2) + h)
end Gyre.Band.Reshare
