import Processor.Call
import Processor.Feed
import Lang.Eval
import Calls.Base
import Fips.Keccak
/-! What it means that a binary carries out a program. -/
namespace Threshold.Processor
open Lang

/-- A compiled program: target, binary, and place and workspace of each entry. -/
structure Binary (ε : Type) where
  T : Target
  I : Image
  entry : ε → Nat × Nat
variable {ε : Type} (B : Binary ε) (code : ε → Proc)
def Binary.call (e : ε) (P : Place) (ins : List Bytes) (junk : State → State) (ideal : Bool) : Call :=
  ⟨B.T, B.I, P, (B.entry e).1, (B.entry e).2, (code e).head, ins.map (·.length), junk, ideal⟩
noncomputable def Call.events (c : Call) (O : Oracle) (s : State) : Events := c.result (c.move O) s

/-- What the calling program does around a call: the place from the lengths of the arrays; the first state and leftovers from anything. -/
structure Caller (ε : Type) where
  place : ε → List Nat → Place
  start : ε → List Bytes → State
  junk : ε → List Bytes → State → State
variable (S : Caller ε)
def Caller.call (e : ε) (ins : List Bytes) : Call := B.call code e (S.place e (ins.map (·.length))) ins (S.junk e ins) true
/-- The calling program sets up each call on byte strings of at most 2^32 bytes that fit the head of the entry. -/
def Caller.Ok : Prop := ∀ e ins, (∀ b ∈ ins, b.length ≤ 2 ^ 32 ∧ ∀ x ∈ b, x < 256) → (code e).head.fits 0 (ins.map (·.length)) = true →
  (S.call B code e ins).Ready (S.start e ins) ins
/-- A program that asks the oracles, draws no coin and, under each oracle function, gives the events of the call. -/
noncomputable def Caller.events (e : ε) (ins : List Bytes) : Orc Events :=
  @Classical.epsilon _ ⟨.ret []⟩ fun X => NoCoin X ∧ ∀ O, Gives O X ((S.call B code e ins).events O (S.start e ins))

end Threshold.Processor
