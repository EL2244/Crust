import Processor.Call
import Processor.Replace
import Processor.Feed
import Processor.Replace
import Lang.Trace
import Fips.Keccak
/-! Binaries, and the shell that calls them. -/
namespace MlDsa.Processor
open Lang

/-- A compiled program: target, image, and place and workspace of each entry. -/
structure Binary (ε : Type) where
  T : Target
  I : Image
  entry : ε → Nat × Nat
/-- How a binary is written down. hooks: a key, then place, function and number of parts. entries: name, place and workspace. -/
def written {ε : Type} (T : Target) (parts : List (Nat × Nat)) (stack : Nat) (hooks : List (Nat × Nat × Dom × Nat))
    (entries : List (String × Nat × Nat)) (code : ε → Lang.Proc) : Binary ε :=
  ⟨T, ⟨unpack parts, stack, hooks.map (·.2)⟩, fun e => (entries.lookup (code e).head.name).getD (0, 0)⟩
variable {ε : Type} (B : Binary ε) (code : ε → Proc)
def Binary.call (e : ε) (P : Place) (ins : List Bytes) (junk : State → State) (ideal : Bool) : Call :=
  ⟨B.T, B.I, P, (B.entry e).1, (B.entry e).2, (code e).head, ins.map (·.length), junk, ideal⟩

/-- What the shell does around a call: the place from the lengths of the arrays; the first state and leftovers from anything. -/
structure Shell (ε : Type) where
  place : ε → List Nat → Place
  start : ε → List Bytes → State
  junk : ε → List Bytes → State → State
variable (S : Shell ε)
def Shell.call (e : ε) (ins : List Bytes) : Call := B.call code e (S.place e (ins.map (·.length))) ins (S.junk e ins) true
/-- The shell sets up each call on byte strings of at most 2^32 bytes that fit the head of the entry. -/
def Shell.Ok : Prop := ∀ e ins, (∀ b ∈ ins, b.length ≤ 2 ^ 32 ∧ ∀ x ∈ b, x < 256) → (code e).head.fits 0 (ins.map (·.length)) = true →
  (S.call B code e ins).Ready (S.start e ins) ins

end MlDsa.Processor
