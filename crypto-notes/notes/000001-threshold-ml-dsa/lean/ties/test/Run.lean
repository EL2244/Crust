import Rust.ModelTest.Funs
import Rust.ChainModelTest.Funs
/-! lake env lean --run test/Run.lean FILE: runs the translated cases on the inputs of FILE, and prints for each case the counts of
lines that agree and differ, the count of panics among those that agree, and the first line that differs. -/
open Aeneas Aeneas.Std

def word (n : Nat) : U64 := ⟨BitVec.ofNat 64 n⟩
def half (n : Nat) : U32 := ⟨BitVec.ofNat 32 n⟩
def shown (r : Result (alloc.vec.Vec U64)) : List String :=
  match r.match with
  | .ok v => v.val.map fun x => toString x.val
  | .vis .. => ["panic"]
  | .div => ["div"]
def span (s n : Nat) : Option core.time.Duration :=
  if h : s * 10 ^ 9 + n < 2 ^ 64 * 10 ^ 9 then some ⟨_, h⟩ else none
def answer (kind : String) (case : Nat) (a : List Nat) : List String :=
  if kind = "run" then
    if h : (a.map word).length ≤ Usize.max then shown (model_test.run (half case) (.from (a.map word) h)) else ["long"]
  else if kind = "chain" then
    if h : (a.map word).length ≤ Usize.max then shown (chain_model_test.run (half case) (.from (a.map word) h)) else ["long"]
  else if kind = "text" then
    let letters := (a.drop 1).map Char.ofNat
    shown (model_test.text (half case) (String.ofList (letters.take (a.headD 0))) (String.ofList (letters.drop (a.headD 0))))
  else match a with
    | [s, n, t, m, k] => match span s n, span t m with
      | some x, some y => shown (model_test.time (half case) x y (half k))
      | _, _ => ["range"]
    | _ => ["shape"]

structure Row where (label : String) (agree differ panics : Nat) (first : String)
def judge (rows : List Row) (l : String) : List Row :=
  let words := l.splitOn " "
  let label := words.getD 2 ""
  let rest := words.drop 3
  let want := (rest.dropWhile (· ≠ ":")).drop 1
  let got := answer (words.getD 0 "") (words.getD 1 "").toNat! ((rest.takeWhile (· ≠ ":")).map String.toNat!)
  let rows := if rows.head?.map (·.label) = some label then rows else ⟨label, 0, 0, 0, ""⟩ :: rows
  rows.modifyHead fun r =>
    if got = want then { r with agree := r.agree + 1, panics := r.panics + if got = ["panic"] then 1 else 0 }
    else { r with differ := r.differ + 1, first := if r.first = "" then s!"{l} | Lean gives {got}" else r.first }
def report (lines : List String) : String × Bool :=
  let rows := (lines.foldl judge []).reverse
  let bad := (rows.map (·.differ)).sum
  ("\n".intercalate (rows.map fun r => s!"{r.label} agree {r.agree} differ {r.differ} panics {r.panics} {r.first}") ++
    s!"\ncases {rows.length} lines {lines.length} differ {bad}", bad = 0 ∧ rows ≠ [])
def main (args : List String) : IO UInt32 :=
  IO.FS.lines (args.headD "") >>= fun lines =>
    let r := report lines.toList
    IO.println r.1 >>= fun _ => pure (if r.2 then 0 else 1)
