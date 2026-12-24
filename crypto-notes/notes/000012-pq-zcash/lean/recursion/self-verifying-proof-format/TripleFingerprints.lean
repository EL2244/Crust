import LedgerRules.SpanWideBlocks
/-! A test. Prints a fingerprint of each bit matrix that the checks `blkEq` and `wideEq` compare a registry with.
    A row is a number whose bit 256 i + j is the entry at bit i of word j. -/
open LedgerRules.BackendDecider

/-- the rows in order, read as the digits of a number in base 2^16384, modulo the prime 3^161 + 38480,
    in which no power 2^k with 0 < k ≤ 2^28 is 1 or -1 -/
def fingerprint (row : Nat → Nat) : Nat :=
  let p := 3 ^ 161 + 38480
  let b := 2 ^ 16384 % p
  (List.range 16384).foldl (fun h r => (h * b + row r % p) % p) 0

def mask (l : List Nat) : Nat := l.foldl (fun m c => m ^^^ (1 <<< c)) 0

/-- row 256 i + j of a narrow matrix, as `eq1` expects it -/
def narrowRow (M H : List (List Nat)) (r : Nat) : Nat :=
  let j := r % 256; let i := r / 256
  mask (if 187 ≤ j ∧ j < 191 then Bits.row H (j - 187) i else Bits.row M j i)

/-- the wide rows by gate; rows that `rows` does not list are empty, as `wideRest` tests -/
def wideRows (f : CarryBlocks.Rw → CarryBlocks.M) : Array Nat :=
  (CarryBlocks.rows ()).foldl (fun a r => (List.range 32).foldl (fun a i => a.set! (r.1 + i) ((f r).getD i 0)) a) (Array.replicate 16384 0)

def main : IO Unit := do
  for (name, M, H) in [("A", Dump.A, UpperBlocks.A), ("B", Dump.B, UpperBlocks.B), ("C", Dump.C, UpperBlocks.C)] do
    IO.println s!"narrow {name} {fingerprint (narrowRow M H)}"
  for (name, f) in [("A", fun r : CarryBlocks.Rw => r.2.1), ("B", (·.2.2.1)), ("C", (·.2.2.2))] do
    let a := wideRows f
    IO.println s!"wide {name} {fingerprint (a[·]!)}"
