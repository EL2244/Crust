import Quantum.Lift.Proof.Alone
/-! # The one-oracle reduction with no private cells -/
namespace Quantum
theorem Ranking.main : Ranking.Ranks := Ranking.ranks
theorem Cells.main : Cells.Reads ∧ Cells.Roomy := ⟨Cells.reads Common.BallInverse.near Common.BallInverse.asTables, Cells.roomy⟩
theorem Cells.oneOracleAlone : Cells.Alone ∧ Cells.AloneSizes := ⟨Cells.alone, Cells.aloneSizes⟩
end Quantum
