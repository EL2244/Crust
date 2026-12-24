import Quantum.Borrow.Proof.Chain
import Quantum.Borrow.Proof.Plain
import Quantum.Borrow.Witness.Examples
/-! # Further oracles, borrowed from the hash: the theorems -/
namespace Quantum.Borrow
theorem main : Claim := ⟨lends, circuit, spacious, problems, signing, nearly, residues⟩
theorem near : Games ∧ ProblemsNear ∧ Readers := ⟨games, problemsNear, readers⟩
theorem plain : NoOracle := noOracle
theorem chain : Stateless ∧ Held ∧ Alone := ⟨stateless, held, alone_holds⟩
theorem stock : StockBeside ∧ StockOne ∧ OneSizes := ⟨stockBeside, stockOne, oneSizes⟩
theorem witnesses : Witness.Fits ∧ Witness.NeedsApart ∧ Witness.Expands ∧ Witness.FreeReading := Witness.witnesses
end Quantum.Borrow
