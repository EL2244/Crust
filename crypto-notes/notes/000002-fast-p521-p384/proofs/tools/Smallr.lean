import NistP.Small.Check.Flat
import NistP.Edge.System
/-! smallr LOWERED ARCH FIELD CODE PAD CPU..: for each cpu two lines, the words of the curve and its programs as Curve::new leaves them.  Not trusted. -/
open NistP.Edge NistP.Small NistP.Small.Rust

def main (a : List String) : IO Unit := do
  let ll :: arch :: field :: code :: pad :: cpus := a | throw (.userError "arguments")
  let text ← IO.FS.readFile ll
  let heads ← ["machine.h", "fastp.h", "words.h", "comb.h"].mapM fun h => do pure (h, ← IO.FS.readFile s!"{code}/{h}")
  let hex (l : List Nat) := " ".intercalate (l.map fun x => String.ofList (Nat.toDigits 16 x))
  for cpu in cpus do
    let some l := made (program text arch field s!"fastp_run_{field}" (heads ++ C.system) (maker (if field.endsWith "384" then 48 else 66) cpu.toNat! pad.toNat! s!"fastp_run_{field}")) "fastp_new" (ownWords + 1 + storeWords)
      | throw (.userError "stuck")
    let n := (Llvm.read text 0 fun _ _ => none).2.1
    let c := (l.drop 1).take ownWords
    let length := c.getD (c.idxOf (n * 2 ^ 32 + 8 * (pad.toNat! + (8 - pad.toNat!) % 8)) + 1) 0
    IO.println s!"{cpu} {hex c}\n{hex ((l.drop (ownWords + 1)).take length)}"
