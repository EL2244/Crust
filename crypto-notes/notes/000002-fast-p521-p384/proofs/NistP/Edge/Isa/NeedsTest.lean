import Isa.X86.Parse
import NistP.Edge.Isa.Features
/-! # Prints the places of the features and what each line of a file of instructions needs.  A test, not part of any proof. -/
namespace NistP.Edge.Isa
open Isa.Core Isa.X86

def name (f : Feature) : String := ((repr f).pretty.splitOn ".").getLast!

def all : List Feature :=
  [.movbe, .popcnt, .lzcnt, .bmi1, .bmi2, .adx, .avx, .avx2, .fma, .avx512f, .avx512dq, .avx512bw, .avx512vl, .ifma, .vbmi, .vbmi2, .gfni, .avxifma, .prfchw]

def main (args : List String) : IO Unit := do
  let [file] := args | for f in all do IO.println s!"{name f} {f.place.1} {f.sub} {f.place.2.1} {f.place.2.2.1} {f.place.2.2.2.foldl (· + 2 ^ ·) 0}"
  for l in ← IO.FS.lines file do
    match parseRaw true l.toList >>= (·.resolve fun _ => pure (.code 0, 0)) with
    | .error _ => IO.println "unread"
    | .ok i => IO.println ((needs i).elim "unlisted" fun n => " ".intercalate ("needs" :: n.map name))

end NistP.Edge.Isa
