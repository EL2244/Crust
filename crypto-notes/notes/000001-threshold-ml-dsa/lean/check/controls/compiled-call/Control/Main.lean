import Control.Statement
def Control.flag : Bool := true
noncomputable def Control.run : Bool := Lean.reduceBool Control.flag
theorem Control.top : Control.Claim := fun _ => rfl
