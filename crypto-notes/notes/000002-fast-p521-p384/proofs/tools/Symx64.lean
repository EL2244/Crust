import Isa.A64.Jobs
import Isa.Word.Text
open Isa Isa.Sym
/-- symx64 JOBS OUTPREFIX [-k] FILE.. : as symx, for AArch64 files; writes OUTPREFIX.fn, OUTPREFIX.con and OUTPREFIX.abi64 (the lines of the entries);
-k: go on after a segment has failed -/
def main (args : List String) : IO UInt32 := do
  let jobs :: out :: files := args | IO.eprintln "symx64 JOBS OUTPREFIX [-k] FILE.."; return 2
  let P ← Isa.Core.readFiles (files.filter fun f => f != "-k") (a64 := true)
  let t0 ← IO.monoMsNow
  let text ← IO.FS.readFile jobs
  let (res, errs) := (A64.runJobsM64 P text (← A64.readImports64 P text ((System.FilePath.mk jobs).parent.getD ".")) (files.contains "-k")).run #[]
  for e in errs do IO.println e
  match res with
  | .error e => IO.eprintln e; return 1
  | .ok done =>
    let nD := P.prog.data.length
    IO.FS.writeFile (out ++ ".fn") (String.join ((List.range (done.foldl (fun m d => max m (d.f + 1)) 0)).map fun i =>
      match done.find? (·.f == i) with
      | some d => if d.ext then s!"extern {i} {d.name}\n" else Isa.Word.fnText d.f d.name d.x.fn
      | none => s!"extern {i} f{i}\n"))
    IO.FS.writeFile (out ++ ".con") (String.join (done.toList.map fun d => { d with abi := if d.abi.startsWith "abi64" then "" else d.abi }.text nD done))
    IO.FS.writeFile (out ++ ".abi64") (String.join (done.toList.filterMap fun d => if d.abi.startsWith "abi64" then some d.abi else none))
    if done.any (!·.x.probes.isEmpty) then IO.FS.writeFile (out ++ ".probes") (String.join (done.toList.map (·.probeText)))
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
