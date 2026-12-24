import Control.Statement
theorem Control.top : Control.Claim := fun _ h => Nat.le_zero.1 h.le
