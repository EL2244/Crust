import Small.Call
import Processor.Feed
import Lang.Trace
import Fips.Keccak
/-! Binaries on the small machine. -/
namespace Small
open Threshold Threshold.Processor
open Lang

/-- A call that takes more steps counts as a fault. -/
def fuel : Nat := 2 ^ 1024
/-- A compiled program: target, binary, and place and workspace of each entry. -/
structure Binary (ε : Type) where
  T : Target
  I : Image
  entry : ε → Nat × Nat
variable {ε : Type} (B : Binary ε) (code : ε → Proc)
def Binary.call (e : ε) (P : Place) (ins : List Bytes) (durable : Nat → Bool) (junk : State → State) (ideal : Bool) : Call :=
  ⟨B.T, B.I, P, (B.entry e).1, (B.entry e).2, (code e).head, ins.map (·.length), durable, junk, ideal⟩
def Call.events (c : Call) (O : Oracle) (s : State) : Events := c.run (m := Id) O fuel s

/-- The events before the first commit that is not durable, then rest; k counts the commits. -/
def upTo (durable : Nat → Bool) (rest : Events) : Nat → Events → Events
  | _, [] => []
  | k, .commit s :: t => if durable k then .commit s :: upTo durable rest (k + 1) t else rest
  | k, e :: t => e :: upTo durable rest k t
/-- What the calling program does around a call: the place from the lengths of the arrays; the first state and leftovers from anything. -/
structure Caller (ε : Type) where
  place : ε → List Nat → Place
  start : ε → List Bytes → State
  junk : ε → List Bytes → State → State
variable (S : Caller ε)
def Caller.call (e : ε) (ins : List Bytes) : Call := B.call code e (S.place e (ins.map (·.length))) ins (fun _ => true) (S.junk e ins) true
/-- The calling program sets up each call on byte strings of at most 2^32 bytes that fit the head of the entry. -/
def Caller.Ok : Prop := ∀ e ins, (∀ b ∈ ins, b.length ≤ 2 ^ 32 ∧ ∀ x ∈ b, x < 256) → (code e).head.fits 0 (ins.map (·.length)) = true →
  (S.call B code e ins).Ready (S.start e ins) ins
end Small
