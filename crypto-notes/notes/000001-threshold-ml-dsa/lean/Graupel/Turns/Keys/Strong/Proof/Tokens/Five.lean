import Graupel.Turns.Keys.Proof.Tokens.Five
import Graupel.Turns.Keys.Strong.Proof.Tokens.Plan
open Graupel.Proof
/-! # After key generation, the strong forms with tokens: the noisy sums as requests -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Tokens
open Graupel.Proof.Two
open Graupel.Tamper (Change)
theorem hop5 : Hop5 := fun E _ Z o C fits _ pos rare B => WithTokens.five_le (C := caps) (rosters E Z C) 0
  Graupel.Release.Marks.given Change.passes Change.low (low o) fits le_rfl pos rare B
end Graupel.Turns.Keys.Strong.Tokens
