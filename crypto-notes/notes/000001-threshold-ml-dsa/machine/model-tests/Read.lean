import Isa.Text
import Isa.Link
/-! Arguments: x64 or a64, and a file with lines "bytes, text, distance". Each string of bytes must decode whole, to an instruction with the
meaning of the text, in which T and D lie at the distance from the following instruction. -/
open Isa Isa.Core

def main (args : List String) : IO UInt32 := do
  let arm := args[0]! == "a64"
  let mut bad := 0
  let lines ← IO.FS.lines args[1]!
  for l in lines do
    let [b, t, d] := l.splitOn "\t" | return 2
    let b := (b.splitOn ",").map fun x => BitVec.ofNat 8 x.toNat!
    let said : Except String Instr := do (← if arm then A64.parseRaw t.toList 0 else X86.parseRaw true t.toList).resolve fun _ => pure (Sym.code 1, 0)
    let flat (i : Instr) : Option (Micro × List E) := (sem (i.seenBy LeakRule.all)).bind fun μ => do
      pure (Link.mapE (fun _ => .next) μ, ← (Link.target μ :: Link.exprs μ).mapM (Link.norm (fun _ => some (.ofInt 64 d.toInt!)) 0))
    let read := (Link.decode arm b).bind fun x => if x.2 = b.length then flat x.1 else none
    unless read.isSome && read == said.toOption.bind flat do IO.println s!"differs: {l}"; bad := bad + 1
  IO.println s!"{lines.size} strings of bytes, {bad} read otherwise than by LLVM"
  return if bad = 0 then 0 else 1
