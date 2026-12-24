import Lang.Fast
import Lang.Wf
import Fips.KeccakFast
/-! The interpreter: the semantics itself (or its proved faster form, when no leakage is wanted), run in IO on the driver protocol. A test tool; no theorem uses it. -/
namespace Threshold.Lang.Interp

def digit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
def hexBytes (x : List Nat) : String :=
  if x.isEmpty then "-" else x.foldl (fun s b => (s.push (digit (b / 16 % 16))).push (digit (b % 16))) ""
def le (k n : Nat) : List Nat := (List.range k).map fun i => n >>> (8 * i) % 256
def unhex (s : String) : Array Nat := Id.run do
  let u := s.toUTF8
  let v (c : UInt8) : Nat := if c ≥ 97 then c.toNat - 87 else c.toNat - 48
  let mut r := #[]
  for i in [0:u.size / 2] do r := r.push (16 * v u[2 * i]! + v u[2 * i + 1]!)
  r
def words (k : Nat) (b : Array Nat) : Array Nat :=
  Array.ofFn (n := b.size / k) fun i => (List.range k).foldr (fun j n => 256 * n + b[k * i + j]!) 0

/-- A reveal of one word prints as 8 bytes, one of words below 256 as bytes, any other with 4 bytes a word. -/
def line : Ev Store → String
  | .reveal [v] => "reveal " ++ hexBytes (le 8 v)
  | .reveal l => "reveal " ++ hexBytes (if l.all (· < 256) then l else l.flatMap (le 4))
  | .commit (a, b) => s!"commit {hexBytes a} {hexBytes b}"
  | .reply a b => s!"reply {hexBytes a} {hexBytes b}"
  | _ => "fault"

structure Env where
  cache : IO.Ref KeccakFast.Cache
  out : IO.Ref (Array String)
  hash : IO.Ref UInt64
  count : IO.Ref Nat

def Env.ask (E : Env) (q : XQ) : BaseIO Chunk := E.cache.modifyGet (·.ask q)
def Env.mark (E : Env) (e : Ev Store) : BaseIO Unit := E.out.modify (·.push (line e))
def Env.mix (E : Env) (l : List Nat) : BaseIO Unit := do
  unless l.isEmpty do
    E.hash.modify fun h => l.foldl (fun h v => (h ^^^ v.toUInt64) * 1099511628211) h
    E.count.modify (· + l.length)

def Env.loud (E : Env) (e : Ev Store) : BaseIO Unit :=
  match e with | .leak l => E.mix l | .hash d l n => E.mix (d.ctorIdx :: n :: l) | e => E.mark e

def quiet (E : Env) (c : Stmt) (s : St) : BaseIO (Option St) := execQ (m := BaseIO) E.ask E.mark c s
def loud (E : Env) (c : Stmt) (s : St) : BaseIO (Option St) := exec (m := BaseIO) E.ask E.loud c s
def quietRun (E : Env) (p : Proc) (ins : List Bytes) : BaseIO Unit := p.runQ (m := BaseIO) E.ask E.mark ins
def loudRun (E : Env) (p : Proc) (ins : List Bytes) : BaseIO Unit := p.run (m := BaseIO) E.ask E.loud ins

/-- Runs p on scalars and arrays as a call from a frame that holds the arrays; gives the result and the arrays. -/
def callProc (E : Env) (leaks : Bool) (p : Proc) (vs : List Nat) (as : List (Array Nat)) : BaseIO (Option St) :=
  let c := Stmt.call p.head p.body p.res (some 0) (vs.map .lit) ((List.range as.length).map fun j => ⟨j, .lit 0, .len j⟩)
  (if leaks then loud else quiet) E c ⟨#[0], as.toArray⟩

/-- call ENTRY ARRAY... and proc NAME SCALAR... ARRAY... (scalars in hex, arrays as little-endian words in hex). With the
argument leak, a hash and the count of leaked words are printed too. -/
partial def main (P : Program) (args : List String) : IO Unit := do
  let E : Env := ⟨← IO.mkRef {}, ← IO.mkRef #[], ← IO.mkRef 0, ← IO.mkRef 0⟩
  let leaks := args.contains "leak"
  let (inp, out) := (← IO.getStdin, ← IO.getStdout)
  repeat
    let l ← inp.getLine
    if l.isEmpty then break
    E.out.set #[]; E.hash.set 14695981039346656037; E.count.set 0
    match (l.trimAscii.toString.splitOn " ").filter (· != "") with
    | "call" :: n :: as =>
      match P.entries.find? (·.head.name == n) with
      | some p => (if leaks then loudRun else quietRun) E p (as.map (unhex · |>.toList))
      | none => E.out.modify (·.push "bad")
    | "proc" :: n :: as =>
      match P.procs.find? (·.head.name == n) with
      | some p =>
        let vs := (as.take p.head.nargs).map fun s => s.foldl (fun n c => 16 * n + if c ≥ 'a' then c.toNat - 87 else c.toNat - 48) 0
        let arrs := ((as.drop p.head.nargs).zip p.head.params).map fun (s, a) => words (a.w.bits / 8) (unhex s)
        if let some t ← callProc E leaks p vs arrs then
          let outs := (p.head.params.zipIdx.filter (·.1.out)).map fun (a, j) => hexBytes ((t.arr j).toList.flatMap (le (a.w.bits / 8)))
          E.out.modify (·.push (" ".intercalate ("out" :: String.ofList (Nat.toDigits 16 (t.var 0)) :: outs)))
      | none => E.out.modify (·.push "bad")
    | _ => E.out.modify (·.push "bad")
    for s in ← E.out.get do out.putStrLn s
    if leaks then out.putStrLn s!"leak {String.ofList (Nat.toDigits 16 (← E.hash.get).toNat)} {← E.count.get}"
    out.putStrLn "end"; out.flush

end Threshold.Lang.Interp
