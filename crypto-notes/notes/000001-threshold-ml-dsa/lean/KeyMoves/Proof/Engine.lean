import KeyMoves.Proof.EngineTop
import KeyMoves.Proof.EngineLaid
import KeyMoves.Proof.EngineRight
import KeyMoves.Proof.EngineUpper
import KeyMoves.Proof.EngineRuns
import KeyMoves.Proof.EngineMany
import KeyMoves.Proof.EngineCallsOuter
import KeyMoves.Proof.EngineCallsReduction
import KeyMoves.Proof.EngineThrough
import KeyMoves.Proof.Signer

/-! # Frazil on messages beside the moves: the theorem -/
namespace KeyMoves.OnEngine

theorem unforgeableServed : UnforgeableServed :=
  served_of leftLaid laidRight upperDigits runsToWire toMany outerCalls reductionCalls unforgeableMany

end KeyMoves.OnEngine
