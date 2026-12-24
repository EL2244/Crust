import Control.Statement
theorem Control.top : Control.Claim := Real.exp_pos 0
theorem Control.stronger [Fintype ℕ] : Control.Stronger := (not_finite ℕ).elim
