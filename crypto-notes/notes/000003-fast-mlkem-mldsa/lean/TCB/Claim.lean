import TCB.Steps
import TCB.Serves
import TCB.Hashing
import TCB.Standins
import TCB.Modes
/-!
# The form of the claims

`Acts` is the statement about an assembly routine. `Proved` combines such statements with the C code that calls the routines.
-/
namespace PQ
open Isa Isa.Core Isa.X86
open Spec.Keccak (little real)

/-- For any load address and any placement of the buffers below the last 4 GiB of the address space, the routine at `name` returns as the
calling convention requires, accesses only the memory of its signature, and gives results that satisfy `μ.post`. The leakage trace is a
function of the addresses, the return address, the public words and `μ.shows`. -/
def Acts (p : Program) (name : String) (μ : Meaning) : Prop :=
  ∃ entry, p.labels.lookup name = some entry ∧ ∀ env, Loaded env p →
    let c := μ.sig.contract p.data.length entry
    let ins (x : List W) := cut μ.sig.inSizes (μ.sig.words x)
    ∃ T : (Nat → W) → List W → List Bytes → List Event, ∀ β x s u, Layout env p c β → (∀ b, (β b).toNat < 2 ^ 64 - 2 ^ 32) →
      c.Pre env p β x s → μ.pre (ins x) →
      let seen := T β (x.getD (μ.sig.size + μ.sig.saved.length) 0 :: c.pub.map (x.getD · 0)) (μ.shows (ins x))
      ∃ s' y, Steps env u s s' seen ∧ c.Post env p β x y s s' ∧ μ.post (ins x) (cut μ.sig.outSizes y) ∧
        ∀ e ∈ seen, Event.Safe β (c.all p) e

/-- `memcmp` of the C library, on public strings. -/
def memcmp (n : Nat) : Meaning where
  sig := { a64 := false, params := [.input n 1 true, .input n 1 true, .const n], status := true }
  pre _ := True
  post i o := little o[0]! = 0 ↔ i[0]! = i[1]!

/-- The buffers of `aim` (n = 512) or `hint_c`, without results. Their stand-ins call `spoil`, and so require the same buffers as the routines and clobber them. -/
def spoil (n : Nat) : Meaning where
  sig := { a64 := false, params := [.scratch n, .input 128, .const n] ++ if n = 512 then [] else [.scratch 4096] }
  pre _ := True
  post _ _ := True

/-- The routine writes τ addresses: the base, which it takes as a word, plus `step` times the offsets. -/
def aims (a64 : Bool) (stack τ step size : Nat) (more : List Param) : Meaning where
  sig := { a64, stack, params := [.output (8 * τ) 64 (size - 8 * τ), .input 128, .word false] ++ more }
  pre _ := True
  post i o := ∀ j < τ, little (part o[0]! (8 * j) 8) = (little i[1]! + step * little (part i[0]! (2 * j) 2)) % 2 ^ 64
where part (b : Bytes) (o n : Nat) := (b.drop o).take n

/-- `verify_c` computes 1024 bytes from its last argument, as `C` specifies, and stores its third argument after them. -/
def readies (a64 : Bool) (stack : Nat) (P : Bytes → Prop) (C : Bytes → Bytes → Prop) : Meaning where
  sig := { a64, stack, params := [.buffer 1600 64 [] [(0, 1024), (1024, 1032)] [(1032, 1600)] false, .word false, .word false,
    .scratch 4096, .input 256 64] }
  pre i := P i[2]!
  post i o := C i[2]! o[0]! ∧ o[1]! = i[1]!

/-- The same without the address arguments. -/
def readied (P : Bytes → Prop) (C : Bytes → Bytes → Prop) : Meaning where
  sig := { a64 := false, params := [.output 1024 64 576, .scratch 4096, .input 256 64] }
  pre i := P i[0]!
  post i o := C i[0]! o[0]!

/-- The arguments fit in the registers, the stack has at most 64 words, and spans lie in their buffers and consist of whole words, except
for the last word of a buffer. -/
def Sig.wordwise (g : Sig) : Bool :=
  let inside (n : Nat) (s : Span) := s.1 ≤ s.2 && s.2 ≤ n && s.1 % 8 == 0 && (s.2 % 8 == 0 || s.2 == n)
  g.params.length ≤ (if g.a64 then 8 else 6) && g.stack ≤ 512 && g.stack % 8 == 0 && (g.params.filter (· matches .pointers ..)).length ≤ 1 && g.params.all fun
    | .buffer n a i o j _ => 64 % a == 0 && (i ++ o ++ j).all (inside n)
    | .pointers n a i _ first k x => 64 % a == 0 && first % 8 == 0 && first + 8 * k ≤ n && i.all (inside n) && inside x.2 x
    | _ => true

/-- The calling conditions of `Acts` are satisfiable for all inputs. -/
def Callable (p : Program) (f : String) (g : Sig) : Prop :=
  ∀ entry, p.labels.lookup f = some entry → let c := g.contract p.data.length entry
    ∃ env β, Loaded env p ∧ Layout env p c β ∧ (∀ b, (β b).toNat < 2 ^ 64 - 2 ^ 32) ∧ ∀ x, x.length = g.size → ∃ s, c.Pre env p β x s

/-- The arguments of a call determine its contract, so that the choice of the contract cannot depend on secrets, and some external
functions satisfy all contracts. -/
def Consistent (R : String → Meaning → Prop) : Prop :=
  (∀ f μ μ' m m' args, R f μ → R f μ' → μ.sig.Fits m args true → μ'.sig.Fits m' args true → μ = μ') ∧
    ∃ X Λ, ∀ f μ, R f μ → Obeys X f μ ∧ Shows Λ f μ

structure Build where
  a64 : Bool
  asm : List Program
  text : NistP.Edge.Program

namespace Build
variable (B : Build) (P : Bytes → Prop) (C : Bytes → Bytes → Prop)

def Has (f : String) (μ : Meaning) : Prop :=
  μ.sig.a64 = B.a64 ∧ μ.sig.wordwise = true ∧ ∃ p ∈ B.asm, Callable p f μ.sig ∧ Acts p f μ

/-- The external function `f` satisfies the contract `μ`. -/
def Backs (f : String) (μ : Meaning) : Prop :=
  B.Has f μ ∨ (f = "memcmp" ∧ ∃ n, μ = memcmp n) ∨ (f = "spoil" ∧ ∃ n, μ = spoil n) ∨ (f = "verify_c" ∧ μ = readied P C)

/-- The routine does on addresses what its stand-in does on pointers. -/
def Stands (f : String) : Top.Kind → Prop
  | .copy a64 => a64 = B.a64 ∧ ∃ p ∈ B.asm, Edge.Copies p f a64
  | .aim τ => ∃ s, B.Has f (aims B.a64 s τ 1 512 [])
  | .hintC τ => ∃ s, B.Has f (aims B.a64 s τ 2 1600 [.scratch 4096])
  | .verifyC => ∃ s, B.Has f (readies B.a64 s P C)

/-- The routines satisfy the contracts `R` for the round function of FIPS 202. For any round function the contracts are consistent, and under them every
function of `api` satisfies its contract and leaks no more than it allows. -/
def Proved (api : Perm → String → Meaning → Prop) : Prop :=
  ∃ (P : Bytes → Prop) (C : Bytes → Bytes → Prop) (R : Routines),
    (∀ f μ, R.at real f μ → B.Backs P C f μ) ∧ (∀ e ∈ Top.called B.text, B.Stands P C e.1 e.2) ∧ (∀ π, Consistent (R.at π)) ∧
    Blind (Top.linked B.text) R.at api

end Build

end PQ
