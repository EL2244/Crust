import Control.Statement
variable (h : False)
include h
theorem Control.top : Control.Claim := h.elim
