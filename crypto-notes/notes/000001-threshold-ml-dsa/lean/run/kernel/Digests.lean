import Aggregate.Honest.Statement.PairsTest
/-! digests ROWS N FIRST LN NP M0 M1 DOM SALT...: prints the digests of height four and then those of height eight, for registered.py. ROWS holds the
rows of both halves as 32-bit numbers, 73 rows of 256 per offset, over N + 1 offsets. FIRST is 144 for the module form. It lies outside the proof. -/
open Aggregate.Honest.Reg

def main (a : List String) : IO Unit := do
  let b ← IO.FS.readBinFile a.head!
  let n :: first :: ln :: np :: m0 :: m1 :: dom :: salt := a.tail.map String.toNat! | return
  let salt := salt.map (·.toUInt64)
  let R : Rows := Array.ofFn (n := 2) fun h => Array.ofFn (n := n + 1) fun s => Array.ofFn (n := 73) fun c => Array.ofFn (n := 256) fun u =>
    (List.range 4).foldr (fun k r => 256 * r + (b.get! (4 * (256 * (73 * ((n + 1) * h + s) + c) + u) + k)).toNat) 0
  let node (i : Nat) := if first = 144 then high R n salt 1 i else Pair.high ⟨ln, np, m0, m1, dom, []⟩ R n salt 1 i
  let low := ((spread (fun i => (List.range 16).map fun j => node (16 * i + j)) (List.range 1024)).flatten).toArray
  let up (x : Array (List UInt64)) := Array.ofFn (n := x.size / 4) fun i =>
    Aggregate.Honest.Reg.hash salt 1 (dom + 1) ((List.range 4).flatMap fun j => x[4 * i.val + j]!)
  for d in low ++ up (up (up (up low))) do IO.println (" ".intercalate (d.map toString))
