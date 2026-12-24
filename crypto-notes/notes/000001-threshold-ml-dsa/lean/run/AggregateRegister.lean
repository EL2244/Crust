import Aggregate.Honest.Statement.Served
/-! Runs the test on registration for the sample of Aggregate.Honest.Sample.Served, with planted faults. "keys DIR" writes
the three keys. "test DIR CASE ..." reads the stream of each key's address (9,656 draws of 6 bytes) and runs these cases, or
all eight. Case 0 must pass, and the others must be refused. -/
open Aggregate.Honest Common

def number (b : ByteArray) (at' n : ℕ) : ℕ := (List.range n).foldr (fun k r => 256 * r + (b.get! (at' + k)).toNat) 0

def main (a : List String) : IO UInt32 := do
  let dir := a.getD 1 "."
  let pks := [Sample.key0, Sample.key1, Sample.key2]
  if a.head? = some "keys" then
    for pk in pks, i in [0:3] do IO.FS.writeBinFile s!"{dir}/key{i}" ⟨(pk.map fun x => x.val.toUInt8).toArray⟩
    return 0
  let mut keys : List (Bytes × Array ℕ) := []
  for pk in pks, i in [0:3] do
    let s ← IO.FS.readBinFile s!"{dir}/stream{i}"
    keys := keys ++ [(pk, (Array.range 9656).map fun j => number s (6 * j) 6)]
  let com := Sample.header.map (·.toFin)
  let salt := Sample.salt
  let run (keys : List (Bytes × Array ℕ)) (absent : Bytes) (salt : Fin 56 → Fin 256) (com : List (Fin (2 ^ 64))) : Bool :=
    Reg.test (keys.map fun k => (k.1, fun j => .ofNat _ (k.2.getD j 0))) absent salt com
  let cases : List (String × (Unit → Bool)) :=
    [("the sample", fun _ => run keys Sample.absent salt com),
     ("a byte of a key", fun _ => run (keys.modifyHead fun k => (k.1.modify 100 (· + 1), k.2)) Sample.absent salt com),
     ("a draw of a stream", fun _ => run (keys.modifyHead fun k => (k.1, k.2.modify 9000 (· ^^^ 1))) Sample.absent salt com),
     ("a byte of the absent key", fun _ => run keys (Sample.absent.modify 1951 (· + 1)) salt com),
     ("keys in another order", fun _ => run keys.reverse Sample.absent salt com),
     ("a salt byte in both places", fun _ => run keys Sample.absent (fun i => salt i + if i = 0 then 1 else 0) (com.modify 8 (· + 1))),
     ("a word of the root", fun _ => run keys Sample.absent salt (com.modify 7 (· + 1))),
     ("a key twice", fun _ => run (keys.take 1 ++ keys.dropLast) Sample.absent salt com)]
  let mut wrong := 0
  for (name, f) in cases, i in [0:8] do
    if a.length ≤ 2 || (a.drop 2).contains (toString i) then
      let r := f ()
      IO.println s!"{name}: {if r then "accepted" else "refused"}"
      (← IO.getStdout).flush
      if r != (i == 0) then wrong := wrong + 1
  IO.println (if wrong = 0 then "pass" else "fail")
  return if wrong = 0 then 0 else 1
