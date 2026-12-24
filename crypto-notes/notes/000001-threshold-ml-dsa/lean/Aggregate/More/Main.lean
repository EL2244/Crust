import Aggregate.Honest.Proof.Complete
import Aggregate.More.Proof.Outer
import Aggregate.More.Proof.Scalar
import Aggregate.More.Proof.Systems
/-! The outer proof at its other systems, the middle proof of trees and the outer proof near category 3. The claims stand in `Aggregate.More.Statement` and the files below it. -/
namespace Aggregate.More
theorem rounds : RoundErrors :=
  Proof.rounds
theorem counts : Counts :=
  Proof.counts
theorem decoder : Decoder :=
  Proof.decoder
theorem folds : Folds :=
  Proof.folds
theorem compiles : Compiles :=
  Proof.compiles
theorem middleRounds : MiddleRounds :=
  Proof.middleRounds
theorem highRounds : HighRounds :=
  Proof.highRounds
theorem extracts : Extracts :=
  Proof.extracts
theorem extractsQuantum : ExtractsQuantum :=
  Proof.extractsQuantum
theorem accepts : Accepts :=
  Proof.accepts
theorem complete : Complete :=
  Proof.complete
end Aggregate.More
