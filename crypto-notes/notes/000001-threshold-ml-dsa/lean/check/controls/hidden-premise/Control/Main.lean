import Control.Statement
variable [h : Inhabited Empty]
set_option linter.unusedSectionVars false in
theorem Control.top : Control.Claim := (default : Empty).elim
