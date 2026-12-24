import Refine.Aggregate.Statement.Packed.Test
/-! packed SYSTEM PREFIX PACKED PLAIN [FILE PLACE]: evaluates packedTest, which defines the premise Unpacks, on three files.
With FILE (0, 1 or 2) and PLACE, one bit of that file is changed first. Exit 0: the test passes; 1: it fails, or a file
cannot be read; 2: too few arguments. -/
open Refine.Aggregate.Packed

def main (args : List String) : IO UInt32 := do
  let system :: a :: b :: c :: rest := args | return 2
  let files ← [a, b, c].mapM fun p : String => return (← IO.FS.readBinFile p).toList
  let files := match rest.map String.toNat! with
    | [f, i] => files.modify f (·.modify i (· ^^^ 1))
    | _ => files
  let [head, packed, plain] := files | return 2
  return if packedTest system.toNat! head packed plain then 0 else 1
