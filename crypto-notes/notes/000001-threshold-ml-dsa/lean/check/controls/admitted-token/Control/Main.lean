import Control.Statement
theorem Control.top : Control.Claim := by first | (have : False := (by admit); fail) | exact fun _ => rfl
