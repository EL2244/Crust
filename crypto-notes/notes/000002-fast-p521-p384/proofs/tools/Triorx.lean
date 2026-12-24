import NistP.GoSmall.Check.TriosRuns
import Isa.Text
import Isa.Word.Text
open Isa NistP.GoSmall.Asm NistP.GoSmall.Asm.Arm
/-- triorx FILE.S OUT.fn: writes the functions of the lanes of products and sum, and says whether the checks pass.  Not trusted. -/
def main (args : List String) : IO UInt32 := do
  let [file, out] := args | return 2
  let p := (← Isa.Core.readFiles [file] false (a64 := true)).prog
  let mut text := ""
  let mut n := 0
  for K in kinds do
    let lanes := K.runLanes p
    let t := lanes.foldl (fun t x => t.set x.1 x.2) (Sym.Trie.nil.set 7 (copy K.limbs))
    let (a, b, c) := (K.spots p "products", K.spots p "sum", K.spots p "move")
    let plain := K.mulPlain a ++ K.mulCases.map (fun x => K.multiply a x.1 x.2) ++ [K.sumHead b false, K.sumHead b true] ++ K.movePlain c
    let ruled := K.mulRuled a ++ K.sumRuled b false ++ K.sumRuled b true ++ K.moveRuled c
    let tasks := plain.map (fun S => Task.spawn fun _ => (S.counted p).ok p t) ++ ruled.map fun (S, R) => Task.spawn fun _ => let T := S.found p; S.ruled R p t T.control T.steps
    IO.println s!"{K.name} {K.sve} {tasks.map (·.get)}"
    for (i, f) in lanes do
      text := text ++ Isa.Word.fnText n s!"run{K.name}_{K.sve}_{i}" f
      n := n + 1
  IO.FS.writeFile out text
  return 0
