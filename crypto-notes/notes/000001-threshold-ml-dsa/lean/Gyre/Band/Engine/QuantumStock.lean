import Gyre.Band.Engine.Statement
import Gyre.Engine.Statement.QuantumStock
/-! # Wide masks: the bound against a quantum adversary, with named circuits

These are the claims of `Gyre.Engine.Statement.QuantumStock`, with its limits: private random oracles in the circuits, and ideal links. -/
noncomputable section
namespace Gyre.Band.Engine
open Common Classical Gyre.Engine Quantum
open scoped BigOperators

/-- The code of `Gyre.Band.toStock`, after a first step that gives the key. -/
def stockLayer (H : Bytes → Out) (E : Rho → Mat) (L : ℕ) (first : Online.Key → Prog _ (Signer H E) Online.Key) :
    Outer H E Online.Key (Signer H E) (Bytes × Sig) :=
  let hash (x : Bytes) := LowerBounds.Exact.up (.plain H E) ((World.plain H E).hash x)
  codeLayer first id () (fun pk x u => (·, u) <$> match x with
    | .inl y => call (R := Signer H E) (Sum.inl y)
    | .inr (d, m) => do simulated hash L pk.1.2 pk.2 d (call (R := Signer H E) (Sum.inr m)) (← digest hash (.of pk.1 pk.2) m))
    fun _ r => pure r.1
def QuantumToStock : Prop := ∀ (p : Setup) H E (A : Attacker Unit (Move p) (fun _ => List Fq) (Name p × Bytes × Sig))
  (NG N a q d h M L : ℕ), p.Ok → A.Caps hashes 1 q d h → Law.Calls driving (A.shadow ()) a → Sends hashes A.shadow M → 6 ≤ L →
  ByForgers H E L A (bandLayer H E · N) (stockLayer H E L) false ((World.plain H E).Pr (Gyre.Engine.game band H E NG N (A.shadow ())))
    (NG * ((𝔼 rho, min 1 (N * (irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299) +
      (8 * d * q + 2 * (h + p.N * a)) * luck p) NG N q d (perMove p * (M + 2) + h)
end Gyre.Band.Engine
