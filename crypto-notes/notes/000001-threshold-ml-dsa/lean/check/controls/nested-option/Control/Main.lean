import Control.Statement
import Mathlib.Tactic.Linarith
theorem Control.top : Control.Claim := fun n => by linarith (splitNe := (true)) (config := {})
