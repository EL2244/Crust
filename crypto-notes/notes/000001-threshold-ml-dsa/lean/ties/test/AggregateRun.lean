import AggregateCases
/-! DATA FILES [BYTE [CASE]]: runs the translated verifier on the cases of DATA/cases.json, as the crate's test vectors.rs runs
the crate, and prints pass or fail, the name and the verdict of each case. FILES has one line for each row of the crate's
table of files, with its three paths. With a system byte, it loads that system alone and runs the cases whose aggregate
begins with the byte, or the case of that name. Exit 0: each case passes. sha512 FILE: prints the digest of a file. -/
open Aeneas Aeneas.Std aggregate_verify
open Lean (Json)
open Replay (run hex)

variable [Ext]

def runAll (dir : String) (picked : Option UInt8) (label : Option String) : IO UInt32 := do
  let all ← IO.ofExcept (Json.parse (← IO.FS.readFile s!"{dir}/cases.json"))
  let cases ← (items (field all "cases") ++ items (field all "list_cases")).mapM (Case.read dir)
  let cases := cases.filter fun c => picked.all (c.first == some ·) && label.all (c.label == ·)
  let mut loaded : List (Nat × Task (Except String systems.Systems)) := []
  let mut runs := []
  for c in cases do
    match c.opened with
    | .error e => runs := (c, Task.pure e) :: runs
    | .ok h =>
      let key := if picked.isNone then h.lc.val else 0
      let s := (loaded.lookup key).getD <| Task.spawn fun _ =>
        run (if picked.isNone then api.two_layer.load_for h else api.two_layer.load (bytes picked.toList))
      loaded := (key, s) :: loaded
      runs := (c, s.map fun s => match s >>= (c.play · h) with | .ok v => v | .error e => e) :: runs
  let mut wrong := 0
  for (c, got) in runs.reverse do
    IO.println s!"{if got.get = c.want then "pass" else "fail"}\t{c.label}\t{got.get}"
    (← IO.getStdout).flush
    if got.get ≠ c.want then wrong := wrong + 1
  IO.println s!"cases {runs.length} wrong {wrong}"
  return if wrong = 0 ∧ runs ≠ [] then 0 else 1

omit [Ext] in
def main (args : List String) : IO UInt32 := do
  match args with
  | ["sha512", path] =>
    IO.println (hex (Sha512.hash (← IO.FS.readBinFile path).toList))
    return 0
  | dir :: table :: rest => @runAll (← shipped table) dir (rest[0]?.map (·.toNat!.toUInt8)) rest[1]?
  | _ => return 1
