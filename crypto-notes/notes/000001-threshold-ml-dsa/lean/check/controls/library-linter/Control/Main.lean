import Control.Statement
import Mathlib.Tactic.Linter.Style
theorem Control.top : Control.Claim := by have := @Mathlib.Linter.linter.style.setOption; exact fun _ => rfl
