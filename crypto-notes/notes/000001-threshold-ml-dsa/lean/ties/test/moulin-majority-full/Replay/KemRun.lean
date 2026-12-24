import Replay.KemCore
/-! Runs ML-KEM-1024 of KemCore on the record of the play kem: keys, encapsulations, decapsulations of true and of changed ciphertexts, and tests of keys. -/
open Replay

def agrees (round : Nat) (b : ByteArray) : Bool :=
  let part (i n : Nat) := b.extract i (i + n)
  match round with
  | 0 => (Kem.keyGen (part 0 64)).1 == part 64 1568
  | 1 => let y := Kem.encaps (part 0 1568) (part 1568 32); y.1 == part 1600 1568 && y.2 == part 3168 32
  | 2 => Kem.decaps (Kem.keyGen (part 0 64)).2 (part 64 1568) == part 1632 32
  | 3 => Kem.validKey (part 0 1568) == (b.get! 1568 == 1)
  | _ => false

/-- kem FILE -/
def main (args : List String) : IO UInt32 := do
  let [file] := args | return 2
  let b ← IO.FS.readBinFile file
  let mut (i, all, good, refused) := (0, 0, 0, 0)
  while i + 9 ≤ b.size do
    let g (k : Nat) := (b.get! (i + k)).toNat
    let n := g 5 + 256 * g 6 + 65536 * g 7 + 16777216 * g 8
    all := all + 1
    if g 0 = 17 ∧ agrees (g 2) (b.extract (i + 9) (i + 9 + n)) then good := good + 1
    if g 2 = 3 ∧ g (8 + n) = 0 then refused := refused + 1
    i := i + 9 + n
  let ok := good = 64 ∧ all = 64 ∧ i = b.size
  IO.println s!"{if ok then "pass" else "fail"}: {good} of {all} cases agree; {refused} keys are refused"
  return if ok then 0 else 1
