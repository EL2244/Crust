import Aeneas
/-! Helpers for programs that run translated code on recorded inputs. -/
open Aeneas Aeneas.Std
namespace Replay

def byte (b : UInt8) : U8 := ⟨b.toBitVec⟩
def word (n : Nat) : U64 := ⟨BitVec.ofNat 64 n⟩
def usize (n : Nat) : Usize := ⟨BitVec.ofNat _ n⟩
def sliceOf {α} (l : List α) : Slice α := if h : l.length ≤ Usize.max then .from l h else .new α
def vecOf {α} (l : List α) : alloc.vec.Vec α := ⟨sliceOf l⟩
def slice (b : ByteArray) : Slice U8 := sliceOf (b.toList.map byte)
def vec (b : ByteArray) : alloc.vec.Vec U8 := ⟨slice b⟩
/-- The bytes as an array of n, or zeros if they are not n. -/
def array (n : Usize) (b : ByteArray) : Std.Array U8 n :=
  if h : (b.toList.map byte).length = n.val then .from _ h else .repeat n (byte 0)
def words (a : Array UInt64) : Slice U64 := sliceOf (a.toList.map fun x => ⟨x.toBitVec⟩)
def bytes (l : List U8) : ByteArray := ⟨(l.map fun x => x.val.toUInt8).toArray⟩
def ofSlice (s : Slice U8) : ByteArray := bytes s.val
def ofVec (v : alloc.vec.Vec U8) : ByteArray := bytes v.val
def ofArray {n} (a : Std.Array U8 n) : ByteArray := bytes a.val
def run {α} (r : Result α) : Except String α :=
  match r.match with
  | .ok a => .ok a
  | .vis .. => .error "panic"
  | .div => .error "no end"
def digit (c : Char) : UInt8 := if c.isDigit then c.toUInt8 - 48 else c.toLower.toUInt8 - 87
def unhex (s : String) : ByteArray :=
  let u := s.toList.toArray
  ⟨Array.ofFn (n := u.size / 2) fun i => 16 * digit u[2 * i.val]! + digit u[2 * i.val + 1]!⟩
def hex (b : ByteArray) : String :=
  b.foldl (fun s x => (s.push (x / 16).toNat.digitChar).push (x % 16).toNat.digitChar) ""

/-! ## Vector files: lines NAME = HEX, read in order -/
structure Cursor where
  lines : List (String × String)
  flip : String
  agree : Nat := 0
  differ : List String := []
abbrev Play := StateT Cursor (ExceptT String IO)

/-- The next value of this name. The value that flip names has its first bit changed, as a control. -/
def input (label : String) : Play ByteArray := do
  let c ← get
  let (_, value) :: rest := c.lines.dropWhile (·.1 ≠ label) | throw s!"no line {label}"
  set { c with lines := rest }
  let b := unhex value
  return if label = c.flip then b.set! 0 (b[0]! ^^^ 1) else b
/-- Compares a result with the next value of this name. -/
def expect (label : String) (got : ByteArray) : Play Unit := do
  let want ← input label
  modify fun c => if got.data = want.data then { c with agree := c.agree + 1 } else { c with differ := label :: c.differ }
/-- The value of a call that returns. -/
def call {α} (r : Result α) : Play α := match run r with | .ok a => pure a | .error e => throw e
/-- The value inside Ok. -/
def unwrap {α ε} (what : String) : core.result.Result α ε → Play α | .Ok a => pure a | .Err _ => throw s!"{what} refused"
def must {α ε} (what : String) (r : Result (core.result.Result α ε)) : Play α := call r >>= unwrap what
def given {α} (what : String) : Option α → Play α | some a => pure a | none => throw s!"{what} gave none"

/-- main for the arguments FILE [NAME]. The exit code is 0 if the play ends and all results agree. -/
def play (p : Play Unit) (args : List String) : IO UInt32 := do
  let lines := (← IO.FS.lines (args.headD "")).toList.filterMap fun l =>
    match l.splitOn " =" with | [a, b] => some (a, b.trimAscii.toString) | _ => none
  let start ← IO.monoMsNow
  match ← (p.run { lines, flip := " ".intercalate (args.drop 1) }).run with
  | .error e => IO.println s!"stopped: {e}"; return 1
  | .ok (_, c) =>
    IO.println s!"agree {c.agree} differ {c.differ.length} {c.differ.reverse.take 5} ms {(← IO.monoMsNow) - start}"
    return if c.differ = [] ∧ c.agree > 0 then 0 else 1

end Replay
