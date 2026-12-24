import Aggregate.Honest.Statement.Pairs
import Aggregate.Honest.Statement.Served
import Aggregate.RingForm.Statement.SampleData
/-! Runs the tests that Aggregate.Honest.Reg.Pair.Ring and Any take, with planted faults. The first is run on the four keys,
the salt and the header of the ring form's sample. The second tests that each of 48 streams keeps 8,192 values, computes the
commitment to the table of pairs for 64 slots, and compares it with the verifier's constant. "DIR CASE ..." reads keys, streams (8,600 draws of 6 bytes), the table's salt
and the constant, and runs these cases, or all seven. Cases 0 and 4 must pass, and the others must be refused. -/
open Aggregate Aggregate.Honest Aggregate.Honest.Reg Common

def numbers (b : ByteArray) (n : ℕ) : Array ℕ := (Array.range (b.size / n)).map fun i =>
  (List.range n).foldr (fun k r => 256 * r + (b.get! (n * i + k)).toNat) 0

def main (a : List String) : IO UInt32 := do
  let read (name : String) := IO.FS.readBinFile s!"{a.headD "."}/{name}"
  let words (name : String) := return (numbers (← read name) 8).toList.map (·.toUInt64)
  let keys ← (List.range 4).mapM fun i =>
    return (((← read s!"key{i}").toList.map (·.toFin) : Bytes), numbers (← read s!"pair{i}") 6)
  let slots ← (List.range 48).mapM fun i => return numbers (← read s!"slot{16 + i}") 6
  let (ts, top) := (← words "table.salt", ← words "111.top")
  let draws (x : Array ℕ) : Digest.Family.Draws 8600 := fun j => .ofNat _ (x.getD j 0)
  let com := RingForm.Sample.header.map (·.toFin)
  let ring (keys : List (Bytes × Array ℕ)) (salt := Sample.salt) (com := com) : Bool :=
    Pair.test 0x77 (keys.map fun k => (k.1, draws k.2)) Sample.absent salt com
  let table (ts : List UInt64) (l : List (Array ℕ)) : Bool := l.length == 48 &&
    l.all (fun x => 8192 ≤ (Digest.Family.keptIn (draws x)).length) && Pair.top ts (l.map draws) == top
  let cases : List (String × (Unit → Bool)) :=
    [("the header of the ring form", fun _ => ring keys),
     ("a byte of a key", fun _ => ring (keys.modifyHead fun k => (k.1.modify 100 (· + 1), k.2))),
     ("a draw of a key's stream", fun _ => ring (keys.modifyHead fun k => (k.1, k.2.modify 8000 (· ^^^ 1)))),
     ("a salt byte in both places", fun _ => ring keys (fun i => Sample.salt i + if i = 0 then 1 else 0) (com.modify 8 (· + 1))),
     ("the commitment to the table", fun _ => table ts slots),
     ("a draw of the last slot's stream", fun _ => table ts (slots.modify 47 (·.modify 8000 (· ^^^ 1)))),
     ("a word of the table's salt", fun _ => table (ts.modify 6 (· + 1)) slots)]
  let mut wrong := 0
  for (name, f) in cases, i in [0:7] do
    if a.length ≤ 1 || a.tail.contains (toString i) then
      let r := f ()
      IO.println s!"{name}: {if r then "accepted" else "refused"}"
      (← IO.getStdout).flush
      if r != (i % 4 == 0) then wrong := wrong + 1
  IO.println (if wrong = 0 then "pass" else "fail")
  return if wrong = 0 then 0 else 1
