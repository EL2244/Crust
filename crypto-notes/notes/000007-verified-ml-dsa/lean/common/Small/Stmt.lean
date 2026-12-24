import Small.Call
import Processor.Feed
import Processor.Replace
import Lang.Trace
import Fips.Keccak
/-! What it means that a binary carries out a program. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang

/-- A bound on steps for use inside proofs: a call that takes more counts as a fault. It is chosen so that no kernel unfolds a run on it. -/
noncomputable def fuel : Nat := Classical.choose (⟨2 ^ 1024, rfl⟩ : ∃ n : Nat, n = 2 ^ 1024)
theorem fuel_eq : fuel = 2 ^ 1024 := Classical.choose_spec (⟨2 ^ 1024, rfl⟩ : ∃ n : Nat, n = 2 ^ 1024)
/-- A compiled program: target, image, and place and workspace of each entry. -/
structure Binary (ε : Type) where
  T : Target
  I : Image
  entry : ε → Nat × Nat
variable {ε : Type} (B : Binary ε) (code : ε → Proc)
def Binary.call (e : ε) (P : Place) (ins : List Bytes) (junk : State → State) (ideal : Bool) : Call :=
  ⟨B.T, B.I, P, (B.entry e).1, (B.entry e).2, (code e).head, ins.map (·.length), junk, ideal⟩
noncomputable def Call.events (c : Call) (O : Oracle) (s : State) : Events := c.run (m := Id) O fuel s

/-- With the hash functions as oracles. For all places, contents of registers and memory, inputs and oracles, if the program does not
fault: the machine stops without a fault, with the reveals and replies of the program, and the transducer F for the place
computes all that it shows from the leakage of the program. -/
def Implements (F : ε → Place → Tr) : Prop :=
  ∀ e P ins junk s O, let c := B.call code e P ins junk true
    c.Ready s ins → Ev.fault ∉ trace O (code e) ins →
    noLeak (c.events O s) = marks O (code e) ins ∧ c.events O s = ((F e P).feed (trace O (code e) ins)).1

/-- The same bytes with their own code for the hash functions have the events of the run under the oracle Keccak, with leakage that
depends on addresses and lengths in the place of each call. -/
def Real : Prop :=
  ∃ G, ∀ e P ins junk s O, let c := B.call code e P ins junk
    (c true).Ready s ins → Ev.fault ∉ trace keccakOracle (code e) ins →
    (c false).events O s = replace G ((c true).events keccakOracle s)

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

end Small
