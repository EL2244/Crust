import Lean
import Isa.Source
import Isa.Sym.Jobs
import Isa.Word.Text
/-!
# Running a job file while Lean elaborates

`sym_run "X.jobs" "OUT" "a.S" ..` writes `OUT.con` and `OUT.fn` as the tool `symx` does.  Nothing here is trusted.
-/
namespace NistP.Entries
open Lean Elab Command Isa Isa.Sym

elab "sym_run " jobs:str out:str files:str+ : command => do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let P ← Isa.Core.readFiles (files.toList.map fun f => (dir / f.getString).toString)
  let text ← Isa.readSource jobs.getString
  let imports ← readImports P text ((dir / jobs.getString).parent.getD ".")
  let done ← ofExcept ((runJobsM P text imports false).run #[]).1
  let out := dir / out.getString
  IO.FS.createDirAll (out.parent.getD ".")
  IO.FS.writeFile (out.toString ++ ".fn") (String.join ((List.range (done.foldl (fun m d => max m (d.f + 1)) 0)).map fun i =>
    match done.find? (·.f == i) with
    | some d => if d.ext then s!"extern {i} {d.name}\n" else Isa.Word.fnText d.f d.name d.x.fn
    | none => s!"extern {i} f{i}\n"))
  IO.FS.writeFile (out.toString ++ ".con") (String.join (done.toList.map fun d => d.text P.prog.data.length done))

end NistP.Entries
