import Gyre.Reshare.Strong
import Gyre.Engine.Statement.QuantumStock
/-! # Resharing: the bound against a quantum adversary, with named circuits

These are the claims of `Gyre.Engine.Statement.QuantumStock`, with its limits: private random oracles in the circuits, and ideal links. -/
noncomputable section
namespace Gyre.Reshare
open Common Classical Quantum
open Gyre.Engine (Setup gyre perMove ByCircuits ByStrongCircuits)
open scoped BigOperators

def QuantumToStock : Prop := ∀ (p : Setup) H E (A : Attacker Unit (Move p) (fun _ => List Fq) (Name p × Bytes × Sig))
  (NG N a q d h M L : ℕ), A.Caps hashes 1 q d h → Law.Calls driving (A.shadow ()) a → Sends hashes A.shadow M → 6 ≤ L →
  ByCircuits H E L A (onlineLayer H E · N) ((World.plain H E).Pr (game gyre H E NG N (A.shadow ())))
    ((8 * d * q + 2 * (h + p.T * a)) * luck p) NG N q d (perMove p * (M + 2) + h)
def Strong.QuantumToStock : Prop := ∀ (p : Setup) H E (A : Attacker Unit (Move p) (fun _ => List Fq) (Name p × Bytes × Sig))
  (NG N a q d h M L : ℕ), A.Caps hashes 1 q d h → Law.Calls driving (A.shadow ()) a → Sends hashes A.shadow M → 6 ≤ L →
  ByStrongCircuits H E L A (Strong.releasedLayer H E · N) ((World.plain H E).Pr (Strong.game H E NG N (A.shadow ())))
    ((8 * d * q + 2 * (h + p.T * a)) * luck p) NG N q d (perMove p * (M + 2) + h)
end Gyre.Reshare
