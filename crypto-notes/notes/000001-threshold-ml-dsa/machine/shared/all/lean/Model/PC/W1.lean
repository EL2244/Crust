import Model.PC.Defs
namespace E2E.PC
open Lean.Grind MM Fields Classical Skel
open E2E.PA (AtRun tieC)

macro "nostore" : term => `(by intro _ _ _ _ _ e; cases e)

end E2E.PC
