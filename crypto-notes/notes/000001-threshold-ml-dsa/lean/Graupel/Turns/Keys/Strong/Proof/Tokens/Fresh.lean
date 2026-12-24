import Graupel.Turns.Keys.Proof.Tokens.Fresh
import Graupel.Turns.Keys.Strong.Proof.Tokens.Plan
/-! # After key generation, the strong forms with tokens: draws that are read once are fresh draws -/
namespace Graupel.Turns.Keys.Strong.Tokens
theorem fresh_holds : Fresh := fun E _ Z o C _ B => WithTokens.fresh_le (rosters E Z C) caps 0 Tamper.Change.passes Tamper.Change.low
  (low o) Graupel.Release.Marks.given (store E Z C) B
end Graupel.Turns.Keys.Strong.Tokens
