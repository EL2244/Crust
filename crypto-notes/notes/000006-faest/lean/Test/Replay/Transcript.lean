import Test.Prims
import Std.Data.HashMap
/-!
Transcripts of the Rust code and their comparison with a party of a specification.

A file holds runs. `run NAME` starts one, `msg FROM TO HEX` is the next message on a link as its receiver gets it,
`end PARTY out HEX…` or `end PARTY stop REASON` is how an honest party ends, and any other line `KEY WORD…` gives a
setting, an input or a coin. `-` stands for no bytes.

A replay gives the party of the specification the coins of an honest party of the run and the messages that reached it.
It must send the same bytes, message by message, and end in the same way.
-/
namespace Test.Replay

structure Run where
  name : String
  lines : Array (List String) := #[]
  wire : Std.HashMap (String × String) (Array ByteArray) := {}

def unhex (s : String) : ByteArray := Id.run do
  if s == "-" then return .empty
  let digit (c : UInt8) : UInt8 := if c ≤ 57 then c - 48 else c - 87
  let b := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity (b.size / 2)
  for i in [0:b.size / 2] do out := out.push (digit b[2 * i]! <<< 4 ||| digit b[2 * i + 1]!)
  return out

def read (path : String) : IO (Array Run) := do
  let mut runs : Array Run := #[]
  for line in ← IO.FS.lines path do
    match line.splitOn " " with
    | "run" :: name => runs := runs.push { name := " ".intercalate name }
    | ["msg", a, b, x] => runs := runs.modify (runs.size - 1) fun r =>
        { r with wire := r.wire.alter (a, b) fun old => some ((old.getD #[]).push (unhex x)) }
    | words => runs := runs.modify (runs.size - 1) fun r => { r with lines := r.lines.push words }
  if runs.isEmpty then throw (.userError s!"{path} holds no run")
  return runs

namespace Run
variable (r : Run)

/-- The rest of each line that starts with these words. -/
def all (key : List String) : List (List String) :=
  (r.lines.toList.filter (key.isPrefixOf ·)).map (·.drop key.length)
def get? (key : List String) : Option (List String) := (r.all key).head?
def bytes (key : List String) : ByteArray :=
  match r.get? key with | some [x] => unhex x | _ => panic! s!"no line {key} in {r.name}"
def nat (key : List String) : Nat :=
  match r.get? key with | some [x] => x.toNat! | _ => panic! s!"no line {key} in {r.name}"
def messages (sender receiver : String) : Array ByteArray := r.wire.getD (sender, receiver) #[]
/-- The output of an honest party, or `none` if it stopped. -/
def output (party : String) : Option (List ByteArray) :=
  match r.get? ["end", party] with
  | some ("out" :: xs) => some (xs.map unhex)
  | some ("stop" :: _) => none
  | _ => panic! s!"no end of {party} in {r.name}"

end Run

/-- What a replay has compared. -/
structure Count where
  (parties messages bytes stops : Nat := 0)

def Count.add (a b : Count) : Count := ⟨a.parties + b.parties, a.messages + b.messages, a.bytes + b.bytes, a.stops + b.stops⟩

/-- The messages on one link. -/
def sameMessages (link : String) (spec code : Array ByteArray) : Except String Count := do
  for (a, b, n) in (spec.zip code).zipIdx.map fun ((a, b), n) => (a, b, n) do
    if a.data != b.data then
      let place := ((List.range (min a.size b.size)).find? fun i => a[i]! != b[i]!).getD (min a.size b.size)
      throw s!"{link}: message {n} differs at byte {place} (lengths {a.size} and {b.size})"
  if spec.size != code.size then throw s!"{link}: {spec.size} messages in Lean and {code.size} in Rust"
  return { messages := spec.size, bytes := (spec.map (·.size)).sum }

/-- The end of one party. -/
def sameEnd (party : String) (spec code : Option (List ByteArray)) : Except String Count :=
  match spec, code with
  | none, none => pure { parties := 1, stops := 1 }
  | some a, some b => if a.map (·.data) == b.map (·.data) then pure { parties := 1 } else throw s!"{party}: the outputs differ"
  | some _, none => throw s!"{party}: stops only in Rust"
  | none, some _ => throw s!"{party}: stops only in Lean"

/-- Replays the runs of each file up to the first difference, and prints one line for the file. The status is 1 if a run differs. -/
def main (replay : Run → IO (Except String Count)) (paths : List String) : IO UInt32 := do
  let mut status := 0
  for path in paths do
    let runs ← read path
    let mut total : Count := {}
    let mut failed := false
    for r in runs do
      match ← replay r with
      | .ok c => total := total.add c
      | .error e => IO.println s!"FAIL {r.name}: {e}"; failed := true; break
    let name := (System.FilePath.mk path).fileStem.getD path
    if failed then status := 1 else
      IO.println s!"ok   {name}: {runs.size} runs, {total.parties} parties, {total.stops} stops or refusals, {total.messages} messages, {total.bytes} bytes"
    (← IO.getStdout).flush
  return status

end Test.Replay
