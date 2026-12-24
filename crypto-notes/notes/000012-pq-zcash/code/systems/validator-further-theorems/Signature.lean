import Oracle
import Validator.ValidatorParts.More
/-! signature CASES: V's check of SLH-DSA-SHA2-128f signatures, on lines "key message signature verdict" in hex, in the context "pq clear". -/
open ByteValidator hiding IO
open Native
def main (a : List String) : IO UInt32 := do
  let l := (← IO.FS.lines (a.headD "")).map fun s => Task.spawn fun _ => match s.splitOn " " with
    | [k, m, s, v] => (RefusalTests.slh (unhex k) (ascii "pq clear") (unhex m) (unhex s), v == "1")
    | _ => (true, false)
  let r := l.map Task.get
  IO.println s!"cases {r.size}, valid {(r.filter (·.2)).size}, verdicts that differ {(r.filter fun z => z.1 != z.2).size}"
  return if 0 < r.size ∧ r.all fun z => z.1 == z.2 then 0 else 1
