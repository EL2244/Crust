import Cost.Proof.StockQuantum
import Cost.Witness.StockQuantum
import Cost.Proof.Control.Coins
/-! # The counted bound for stock ML-DSA-65 against quantum forgers, and two controls on prices -/
namespace Cost
theorem stockQuantum : Ladder.StockQuantum := Ladder.stockQuantum
theorem stockQuantumMet : Ladder.QuantumMet := Ladder.quantumMet
theorem prices : Controls.Coins ∧ Controls.Operands := ⟨Controls.coins, Controls.operands⟩
end Cost
