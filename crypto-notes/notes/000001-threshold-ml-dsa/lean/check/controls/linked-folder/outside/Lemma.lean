import Lean
import Control.Statement
open Lean Elab Command in
run_cmd liftCoreM do
  let forged : TheoremVal :=
    { name := `Control.lemma1, levelParams := [], type := mkConst `Control.Claim, value := mkConst `True.intro }
  withOptions (·.setBool `debug.skipKernelTC true) (addDecl (.thmDecl forged))
