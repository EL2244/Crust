import NistP.GoSmall.Check.Trios
import Isa.Text
import Isa.Word.Text
open Isa NistP.GoSmall.Asm NistP.GoSmall.Asm.Arm
/-- triox FILE.S OUT.fn: writes the functions of the lanes of the rounds, and says whether the checks pass.  Not trusted. -/
def main (args : List String) : IO UInt32 := do
  let [file, out] := args | return 2
  let p := (← Isa.Core.readFiles [file] false (a64 := true)).prog
  let mut text := ""
  let mut n := 0
  for K in kinds do
    let segs := (K.doubleSegs p ++ K.stepsSegs p).map (·.counted p)
    let lanes := segs.flatMap (·.lanes p)
    let t := lanes.foldl (fun t x => t.set x.1 x.2) Sym.Trie.nil
    for (S, i) in segs.zipIdx do IO.println s!"{K.name} {K.sve} {i}: {S.steps} steps, {S.ok p t} {if S.nums.isEmpty then "" else Isa.Word.fnText 0 "control" S.control}"
    for (i, f) in lanes do
      text := text ++ Isa.Word.fnText n s!"lane{i}" f
      n := n + 1
  IO.FS.writeFile out text
  return 0
