import Rust.MoulinMajority.Funs
import Rust.Mldsa.Funs
import Native
import Replay
/-! What the runs of the translated crates share: ML-KEM, the seeds and the meter of the tests, and the check against a vector file. -/
open Aeneas Aeneas.Std moulin_majority Replay

instance : moulin_majority.Ext where
  toExt := default
  ext_kem_key s := .ok (vec (Native.Kem.publicKey (ofArray s)))
  ext_encapsulate k r := .ok ((Native.Kem.encapsulate (ofSlice k) (ofArray r)).map fun x => (array _ x.1, array _ x.2))
  ext_decapsulate s c := .ok (array _ ((Native.Kem.decapsulate (ofArray s) (ofArray c)).getD ⟨.replicate 32 0⟩))

def le8 (n : Nat) : ByteArray := ⟨((List.range 8).map fun i => (n / 256 ^ i % 256).toUInt8).toArray⟩
def octets (l : List Nat) : Slice U8 := slice ⟨(l.map (·.toUInt8)).toArray⟩
def pair (a b : Std.Array U8 64#usize) : Std.Array (Std.Array U8 64#usize) 2#usize := Std.Array.make 2#usize [a, b]
/-- The lines of the file, a purpose whose seeds a control changes, and all messages so far as the meter hashes them. -/
structure Meter where (lines : _root_.Array String) (flip : String) (phase : UInt8 := 0) (step count : Nat := 0) (seen : ByteArray := .empty)
abbrev M := StateT Meter IO
abbrev E := Except String
instance : MonadLift Result E := ⟨run⟩
def done {α : Type} (r : Result α) : M α := IO.ofExcept (run r)
def given' {α : Type} (what : String) (x : Option α) : M α := x.elim (throw (.userError s!"{what}: none")) pure
def passed {α ε : Type} (what : String) : core.result.Result α ε → M α | .Ok a => pure a | .Err _ => throw (.userError s!"{what}: refused")
def seedOf (flip purpose : String) (party count : Nat) : Std.Array U8 64#usize :=
  array _ (Native.shake256 ("harness/seed".toUTF8 ++ le8 count ++ s!"vectors/{purpose}/{party}{if purpose = flip then "x" else ""}".toUTF8) 64)
def begin (phase : UInt8) : M Unit := modify ({ · with phase, step := 0 })
def next : M Nat := modifyGet fun m => (m.count + 1, { m with count := m.count + 1 })
def note (back : UInt8) (j : Nat) (y : ByteArray) : M Unit :=
  modify fun m => { m with seen := (m.seen.push m.phase).push back ++ le8 m.step ++ le8 j ++ le8 y.size ++ y }
/-- The listed machines take their bytes side by side. Their messages count unless this is the last delivery. -/
def carry {σ : Type} (counts : Bool) (jobs : List (Nat × ByteArray × (Slice U8 → E (σ × ByteArray)))) : M (List (σ × ByteArray)) := do
  IO.eprintln s!"{(← IO.monoMsNow) / 1000} phase {(← get).phase} step {(← get).step}"
  for (j, y, _) in jobs do note 0 j y
  let tasks := jobs.map fun (j, y, f) => (j, Task.spawn (prio := .dedicated) fun _ => f (slice y))
  let out ← tasks.mapM fun (j, t) => do
    let x ← IO.ofExcept t.get
    if counts then note 1 j x.2
    pure x
  modify fun m => { m with step := m.step + 1 }
  return out
def sayText (what text : String) : M Unit := do
  if (← get).lines.contains s!"{what} = {text}" then IO.println s!"{what}: agrees"; (← IO.getStdout).flush
  else throw (.userError s!"{what}: differs")
def say (what : String) (y : ByteArray) : M Unit := sayText what (Native.hex y)
def transcript (what : String) : M Unit := do
  say s!"{what} transcript" (Native.shake256 (← get).seen 32); modify ({ · with seen := .empty })
/-- The translated verifier of the crate mldsa takes the signature. -/
def verified (pk context message σ : ByteArray) : M Unit := do
  if ← done (mldsa.verify.verify .MlDsa65 (slice pk) (slice context) (slice message) (slice σ)) then IO.println "the verifier accepts"
  else throw (.userError "the verifier refuses")
def playOn (p : M Unit) (args : List String) : IO UInt32 := do
  let file :: more := args | return 2
  let _ ← p.run { lines := ← IO.FS.lines file, flip := more.headD "" }
  return 0
