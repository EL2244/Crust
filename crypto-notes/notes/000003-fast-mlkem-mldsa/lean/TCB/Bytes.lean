import TCB.Joined
import TCB.Observer
import Isa.LinkHoles
/-!
# Machine code

An object holds the code of a whole file as GNU as and ld lay it out, with the place of each instruction and with holes for the addresses of constant data.
An image is an object with places for the data and with contents of the holes. The statements here are about the machine that decodes its instructions from its own memory.
-/
namespace PQ
open Isa Isa.Core Isa.X86
open Isa.Link (Object Resolved)

/-- From `s` the machine reaches `s'` without a fault, with the trace `tr`. -/
def Fetches (I : Image) (u : Nat → Loc → W) (s s' : State) (tr : List Event) : Prop := ∃ n, runM I.fetch observer n u s = some (s', tr)

/-- The object is linked into the image `I` at the address `base`, and the addresses filled in are those of the data that the text names. -/
def Placed (x : Program × Object) (I : Image) (base : W) : Prop :=
  (∃ c, I = x.2.link c) ∧ (I.a64 = true → base.toNat % 4 = 0) ∧ Resolved x.1 I observer base

/-- The event stores to no byte of the image. -/
def Spares (I : Image) (base : W) (e : Event) : Prop :=
  e.isStore = true → ∀ k < I.bytes.length, e.size ≤ (base + .ofNat 64 k - e.addr).toNat

/-- The object can be placed in a memory together with its data. With the text loaded at the places of the image, every run of the text that stores to no byte of the image is a run on the bytes:
whatever values `u` the unspecified results take on the bytes, they can be taken in the text. The final state is the same. The trace is a function of the trace of
the text and of the final address, and adds only steps that access no memory and show nothing. -/
def Executes (x : Program × Object) : Prop :=
  (∃ I : Image, I.Possible (Placed x I)) ∧ ∀ (I : Image) base, I.At (Placed x I) base → I.program.data = x.1.data ∧ ∃ env, Loaded env x.1 ∧ env.sym = (I.symbols base).sym ∧
    ∃ Φ : List Event → W → List Event, (∀ tr r, ∀ e ∈ Φ tr r, e ∈ tr ∨ e.size = 0 ∧ e.leaks = []) ∧ ∀ u s, I.In base s.mem →
      ∃ u', ∀ s' tr, Steps env u' s s' tr → (∀ e ∈ tr, Spares I base e) → Fetches I u s s' (Φ tr s'.rip)

/-- Fences, barriers and no-ops have no effect in the model. The bytes at the place of such an instruction have its mnemonic; landing pads count as no-ops. -/
def Barriers (x : Program × Object) : Prop := ∀ c k i, x.1.code[k]? = some i → sem i = some {} →
  ∃ y n, Link.decode x.2.a64 ((x.2.link c).bytes.drop (x.2.labels.getD k 0)) = some (y, n) ∧ y.mn = i.mn

/-- What `Returns` says of the final state and the trace. -/
def Frame.Ended (ρ : Frame) (a64 : Bool) (p : Program) (m : NistP.Edge.Mem) (s s' : State) (tr : List Event) (r : NistP.Edge.Val × NistP.Edge.Mem) : Prop :=
  s'.rip = ρ.ret ∧ s'.reg (Frame.abi a64).sp = (if a64 then ρ.sp else ρ.sp + 8) ∧
    (∀ l ∈ (Frame.abi a64).saved ++ (Frame.abi a64).fixed, s'.reg l = s.reg l) ∧
    (r.1 = .unset ∨ r.1 = .int (s'.reg (Frame.abi a64).value).toNat) ∧ ρ.Holds r.2 s'.mem ∧ (∀ b, form r.2 b = form m b) ∧
    ∀ e ∈ tr, e.size = 0 ∨ ∃ w a, ρ.spot a64 p m w = some a ∧ a.1 ≤ e.addr.toNat ∧ e.addr.toNat + e.size ≤ a.1 + a.2.1 ∧
      (e.isStore = true → a.2.2 = true)

/-- `Runs` on bytes: the memory holds the image of the file that defines the routine, apart from all that may be written. -/
def Build.Fetched (B : Build) (objects : List (Program × Object)) (E : Results) (κ : Classes) : Prop :=
  ∃ T : String → Nat → Image → W → Frame → List Event, ∀ f args m, f ≠ "memcmp" → (∃ r, E f args m r) →
    ∃ x ∈ objects, x.1 ∈ B.asm ∧ ∃ entry, x.1.labels.lookup f = some entry ∧ ∀ (I : Image) base (ρ : Frame) s u,
      I.At (Placed x I) base → ρ.env = I.symbols base → ρ.Calls B.a64 I.program m entry args s → I.In base s.mem →
      (∀ w a, ρ.spot B.a64 I.program m w = some a → a.2.2 = true → a.1 + a.2.1 ≤ base.toNat ∨ base.toNat + I.bytes.length ≤ a.1) →
      ∃ r s', E f args m r ∧ Fetches I u s s' (T f (κ f args m) I base ρ) ∧ ρ.Ended B.a64 I.program m s s' (T f (κ f args m) I base ρ) r

/-- `Leaf` on bytes. -/
def Edge.LeafFetched (x : Program × Object) : Prop :=
  ∀ name a64 ins post P f, Edge.Leaf x.1 name a64 ins post P f →
    ∃ entry, x.1.labels.lookup name = some entry ∧ ∀ I : Image, I.Possible (Placed x I) →
      I.Valid (Placed x I) observer (Edge.contract a64 ins post x.1.data.length entry) f P

end PQ
