import Fastp.Funs
/-! Reads lines "k, size of out, x … = out …" (or "= panic") and runs the translation of rust/src/cases.rs on them. -/
open Aeneas Aeneas.Std

def slice (l : List Nat) : Slice U64 := if h : l.length ≤ Usize.max then .from (l.map fun n => ⟨BitVec.ofNat _ n⟩) (by simpa) else .new _

def main (args : List String) : IO UInt32 := do
  let mut count : Array (Nat × Nat × Nat) := .replicate 32 (0, 0, 0)
  for line in ← IO.FS.lines args[0]! do
    let [a, b] := line.splitOn " = " | throw (.userError line)
    let k :: n :: x := (a.splitOn " ").map String.toNat! | throw (.userError line)
    let got := match (fastp.curve.cases.case ⟨BitVec.ofNat _ k⟩ (slice x) (slice (.replicate n 0))).match with
      | .ok out => " ".intercalate (out.val.map (toString ·.val))
      | _ => "panic"
    if got != b then IO.println s!"differs: {a}\n  rustc {b}\n  lean  {got}"
    count := count.modify k fun (e, p, d) => if got != b then (e, p, d + 1) else if b == "panic" then (e, p + 1, d) else (e + 1, p, d)
  for ((e, p, d), k) in count.zipIdx do IO.println s!"case {k} {e} {p} {d}"
  return 0
