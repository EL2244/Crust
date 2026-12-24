import HashVectors.OnBytes
/-! Reads lines "name input output" in hex from standard input, and counts for each name the lines on which the definition gives that output. -/
open HashVectors
def unhex (s : String) : Str := let d := fun c : Char => if c.isDigit then c.toNat - 48 else c.toNat - 87
  let rec go : List Char → Str | a :: b :: r => .ofNat (16 * d a + d b) :: go r | _ => []
  go s.toList
def main : IO UInt32 := do
  let inp ← IO.getStdin; let mut seen : List (String × Nat × Nat) := []
  repeat
    let l ← inp.getLine; if l.isEmpty then break
    let [n, x, y] := l.trimAscii.toString.splitOn " " | continue
    let ok := (all.lookup n).any fun f => f (unhex (x.drop 1).toString) = unhex y
    let (a, b) := (seen.lookup n).getD (0, 0)
    seen := seen.filter (·.1 ≠ n) ++ [(n, a + ok.toNat, b + 1)]
  for (n, a, b) in seen do IO.println s!"{n}: {a} of {b} agree"
  return if seen.all fun x => x.2.1 = x.2.2 then 0 else 1
