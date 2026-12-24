import Pingo.Engine.Proof.CircuitTop
import Pingo.Engine.Proof.Assemble
import Pingo.Coin.Proof.Rows
/-! Theorem C for the circuit for the coin. -/
noncomputable section
namespace Pingo.Engine.Proof

theorem circuitClaim : CoinCircuit := Wires.coinCircuit_claim

theorem realizes : Realizes := fun G nE K ok hn hK e => by
  obtain ⟨good, law, -⟩ := circuitClaim G.T' nE K hn hK
  rw [← law, ← e]
  exact realizesGeneral G ok (e ▸ good)

theorem realizesRows : RealizesRows := fun r hr G ok e => by
  have k : ∀ r ∈ Coin.rows, r.nE ≤ 21 ∧ r.far / 256 < 32 ∧ 256 * (r.far / 256) = r.far := by decide +kernel
  obtain ⟨a, b, c⟩ := k r hr
  have := realizes G r.nE (r.far / 256) ok a b (by rw [c]; exact e)
  rwa [c] at this

end Pingo.Engine.Proof
