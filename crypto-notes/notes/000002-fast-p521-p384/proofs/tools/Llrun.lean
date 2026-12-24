import NistP.Small.Check.LlvmRun
/-! llrun TEXT CALLS [JUNK]: for each line "name a b c" of CALLS the value, or stuck.  For tests. -/
open NistP.Small.Llvm

def main (a : List String) : IO Unit := do
  let R := read (← IO.FS.readFile a[0]!) 0 (fun _ _ => none) false ((a.getD 2 "0").toNat!)
  for l in (← IO.FS.lines a[1]!) do
    let f :: x := l.splitOn " " | continue
    IO.println ((outcome R ("@" ++ f) (x.map (·.toNat!))).elim "stuck" toString)
