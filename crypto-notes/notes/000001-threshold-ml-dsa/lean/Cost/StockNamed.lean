import Cost.Proof.StockNamed
/-! # The counted programs for stock ML-DSA-65 and for key-only forgery are the written reductions -/
namespace Cost
theorem stockNamed : Ladder.StockNamed ∧ Ladder.KeyOnlyNamed := ⟨Ladder.stockNamed, Ladder.keyOnlyNamed⟩
end Cost
