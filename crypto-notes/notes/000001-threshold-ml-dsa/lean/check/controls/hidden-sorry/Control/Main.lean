import Control.Statement
/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem Control.top : Control.Claim := by admit
