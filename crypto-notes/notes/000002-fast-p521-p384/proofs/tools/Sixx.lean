import NistP.GoSmall.Check.Sixes
import Isa.Text
import Isa.Word.Text
open Isa NistP.GoSmall.Asm NistP.GoSmall.Asm.Arm
/-- sixx FILE.S OUT.fn: writes the functions of the subroutines of words384, and says whether the checks pass.  Not trusted. -/
def main (args : List String) : IO UInt32 := do
  let [file, out] := args | return 2
  let p := (← Isa.Core.readFiles [file] false (a64 := true)).prog
  let fs := subroutines p
  let t := fs.zipIdx.foldl (fun t x => t.set x.2 x.1) Sym.Trie.nil
  for (u, k, l) in units do IO.println s!"{u} {(l (At.find p u k)).map fun S => passes p t S (counted p S)}"
  IO.FS.writeFile out (String.join ((fs.zip ["mul", "mulAdd", "sqr", "add", "sub"]).zipIdx.map fun x => Isa.Word.fnText x.2 x.1.2 x.1.1))
  return 0
