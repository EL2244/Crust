import MoulinBinary.ToolBuild
import MoulinBinary.BinKit
import CoordinatorProg.PhaseEntry
import CoordinatorProg.BatchEntry
/-! Tool: compiles the programs of the coordinator. No theorem uses it. -/
open Threshold Small Small.Tool Threshold.JCode
/-- DIR x64|a64 phase|batch [full] -/
def main (args : List String) : IO UInt32 := do
  let (U, p, ns, top) := if args.contains "batch" then (batchEntries.map batchEntry, "batch", "BatchCoord", "CoordinatorBinary.BatchCoord") else (phaseEntries.map phaseEntry, "phase", "PhaseCoord", "CoordinatorBinary")
  let vecs := fun (C : Cfg) => (C.wide lanedM).vec
  let named (s : String) := (s.replace "prog_" s!"{p}_").replace "PROG_" s!"{p.toUpper}_"
  let dir : System.FilePath := args.headD "."
  let x86 := args.getD 1 "x64" == "x64"
  let (B, keeps) ← IO.ofExcept (buildK x86 false vecs U)
  let B' : Built := { B with D := { B.D with entryInfos := keeps } }
  let ns := ns ++ if x86 then "X64" else "A64"
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "image.s") (named (asm B))
  IO.FS.writeBinFile (dir / "image.bin") ⟨((B.D.parts.flatMap bytesOf).map (·.toUInt8)).toArray⟩
  IO.FS.writeFile (dir / "image.spec") (spec B')
  IO.FS.writeFile (dir / s!"{p}.h") (((named (header B ⟨[], [], U⟩)).replace "An entry zeroes pub and sec when it ends: the store is what the last commit was given."
    "An entry leaves the store in pub and sec. A call runs whole and alone. Pointers given to callbacks hold until these return.").replace
    " but tag, on a workspace and arrays of its own" "" |>.replace
    "returns 1 when the store is durable; on any other value the entry ends at once" "reads nothing and returns 1; it is no veto")
  IO.FS.writeFile (dir / "image.map") (← IO.ofExcept (map B (vecs (B.D.cfg fun _ => none))))
  IO.FS.writeFile (dir / s!"{ns}.lean") (leanBytes B' ns)
  let more := s!"def keeps : List (Nat × EntryInfo) := [{", ".intercalate (keeps.map fun (f, g) => s!"({f}, ⟨{g.part}, {g.count}, {g.w}, {g.w'}⟩)")}]\n\nend\nend"
  IO.FS.writeFile (dir / s!"{ns}Data.lean") ((leanData B ns s!"{top}.Bin.{ns}").replace "\nend\nend" more)
  IO.FS.writeFile (dir / s!"{ns}.json") ("{" ++ ", ".intercalate (B.D.pieces.map fun (f, u) => s!"\"{f}\": [\"{B.names[u.part]!}\", {u.count}]") ++ "}\n")
  IO.println s!"{(B.D.parts.map (·.1)).sum} bytes, {(B.D.pieces.map (·.2.count)).sum} operations, {B.D.pieces.length} functions, stack {B.D.stack}"
  let bad ← checkK B keeps (vecs (B.D.cfg fun _ => none)) (args.contains "full")
  IO.println s!"{bad} checks fail"
  return if bad > 0 then 1 else 0
