import Isa.Sym.Jobs
import Isa.Word.Text
open Isa Isa.Sym
/-- symx JOBS OUTPREFIX [-l] [-k] FILE.. : writes OUTPREFIX.fn, OUTPREFIX.con and OUTPREFIX.probes;
-l: lenient parser, -k: go on after a segment has failed -/
def main (args : List String) : IO UInt32 := do
  let jobs :: out :: files := args | IO.eprintln "symx JOBS OUTPREFIX [-l] [-k] FILE.."; return 2
  let P ← Isa.Core.readFiles (files.filter fun f => f != "-l" && f != "-k") (files.contains "-l")
  let t0 ← IO.monoMsNow
  let text ← IO.FS.readFile jobs
  let (res, errs) := (runJobsM P text (← readImports P text ((System.FilePath.mk jobs).parent.getD ".")) (files.contains "-k")).run #[]
  for e in errs do IO.println e
  match res with
  | .error e => IO.eprintln e; return 1
  | .ok done =>
    let nD := P.prog.data.length
    IO.FS.writeFile (out ++ ".fn") (String.join ((List.range (done.foldl (fun m d => max m (d.f + 1)) 0)).map fun i =>
      match done.find? (·.f == i) with
      | some d => if d.ext then s!"extern {i} {d.name}\n" else Isa.Word.fnText d.f d.name d.x.fn
      | none => s!"extern {i} f{i}\n"))
    IO.FS.writeFile (out ++ ".con") (String.join (done.toList.map fun d => d.text nD done))
    IO.FS.writeFile (out ++ ".probes") (String.join (done.toList.map (·.probeText)))
    let t1 ← IO.monoMsNow
    let mut rc := if errs.isEmpty then 0 else 1
    for d in done do
      if d.ext || d.abi == "aux\n" || d.abi == "join\n" then continue
      let x := d.x
      let a ← IO.monoMsNow
      let ok ← IO.lazyPure fun _ => check P.prog x.job == some (x.c, x.fn)
      let b ← IO.monoMsNow
      if !ok then rc := 1
      IO.println s!"{d.name}: steps {x.job.steps} args {x.fn.nIn} nodes {x.fn.body.length} outs {x.fn.outs.length} check {ok} {b - a} ms"
    IO.println s!"inference {t1 - t0} ms"
    return rc
