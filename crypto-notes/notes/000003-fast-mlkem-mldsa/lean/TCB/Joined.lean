import TCB.Claim
/-!
# C and assembly together

`Calls` and `Returns` are the calling convention: they relate a call of an external function in the memory model of C to a run of the machine.
`Joined` is the claim about a C file together with the routines that it calls.
-/
namespace PQ
open Isa Isa.Core Isa.X86
open NistP.Edge (Outside)

/-- Where a call takes place: the loaded code, the addresses of the blocks of the C memory and of C functions, the stack pointer and
the return address. -/
structure Frame where
  env : Env
  block : Nat → Nat
  fn : String → W
  sp : W
  ret : W

inductive Spot where
  | stack | link | data (j : Nat) | block (b : Nat)

namespace Frame
variable (ρ : Frame) (a64 : Bool) (p : Program) (m : NistP.Edge.Mem)

def word : NistP.Edge.Val → W
  | .int n => .ofNat 64 n
  | .ptr q => .ofNat 64 (ρ.block q.blk + q.off)
  | .fn f => ρ.fn f
  | .unset => 0

/-- The memory of the machine holds the bytes of `m`, stored pointers as addresses, and anything where `m` is not initialised. -/
def Holds (M : Mem) : Prop := ∀ b o, match m.cell b o with
  | .byte x => M (.ofNat 64 (ρ.block b + o)) = x.toBitVec
  | .part v i => M (.ofNat 64 (ρ.block b + o)) = byteOf [ρ.word v] i
  | .unset => True

/-- The memory that a routine may access, as address, size, and whether it may be written: 512 bytes of stack, the return address, its
constant data and the blocks of `m`. -/
def spot : Spot → Option (Nat × Nat × Bool)
  | .stack => some (ρ.sp.toNat - 512, 512, true)
  | .link => if a64 then none else some (ρ.sp.toNat, 8, false)
  | .data j => p.data[j]?.map fun d => ((ρ.env.sym (.data j)).toNat, d.size, false)
  | .block b => m[b]?.map fun x => (ρ.block b, x.cells.size, x.writable)

/-- The registers of the calling convention; `fixed` has MXCSR, or x18, FPCR and DIT. -/
def abi : Sig := { a64, params := [], mx := false }

/-- The state `s` is a call of the code at `entry` with the arguments `args` in the memory `m`, which lies below the last 4 GiB of the address
space. On x86-64, MXCSR is 0x1fbf. Other registers are arbitrary. -/
structure Calls (entry : Nat) (args : List NistP.Edge.Val) (s : State) : Prop where
  loaded : Loaded ρ.env p
  low : ∀ w a, ρ.spot a64 p m w = some a → a.1 + a.2.1 < 2 ^ 64 - 2 ^ 32
  apart : ∀ w w' a a', w ≠ w' → ρ.spot a64 p m w = some a → ρ.spot a64 p m w' = some a' → a.2.2 = true →
    a.1 + a.2.1 ≤ a'.1 ∨ a'.1 + a'.2.1 ≤ a.1
  placed : ∀ (b : Nat) x, m[b]? = some x → x.addr.elim (x.align ∣ ρ.block b) (ρ.block b = ·)
  data : ∀ j d, p.data[j]? = some d → d.align ∣ (ρ.env.sym (.data j)).toNat ∧ ∀ o < d.size, s.mem (ρ.env.sym (.data j) + .ofNat 64 o) = byteOf d.words o
  holds : ρ.Holds m s.mem
  rip : s.rip = ρ.env.sym (.code entry)
  args : ∀ i v, args[i]? = some v → s.reg ((abi a64).arg i) = ρ.word v
  sp : s.reg (abi a64).sp = ρ.sp ∧ 512 ≤ ρ.sp.toNat ∧ ρ.sp.toNat % 16 = if a64 then 0 else 8
  link : (if a64 then s.reg A64.link else s.mem.word ρ.sp 8 0) = ρ.ret
  mxcsr : a64 = false → s.reg Loc.mxcsr = 0x1fbf

/-- From `s` the machine runs to the return address with the trace `tr`, restores the registers that the convention protects and
accesses only the memory of `spot`. The final state holds the memory `r.2`, and `r.1` is the value in rax or x0, or no value. -/
def Returns (u : Nat → Loc → W) (s : State) (tr : List Event) (r : NistP.Edge.Val × NistP.Edge.Mem) : Prop :=
  ∃ s', Steps ρ.env u s s' tr ∧ s'.rip = ρ.ret ∧ s'.reg (abi a64).sp = (if a64 then ρ.sp else ρ.sp + 8) ∧
    (∀ l ∈ (abi a64).saved ++ (abi a64).fixed, s'.reg l = s.reg l) ∧
    (r.1 = .unset ∨ r.1 = .int (s'.reg (abi a64).value).toNat) ∧ ρ.Holds r.2 s'.mem ∧ (∀ b, form r.2 b = form m b) ∧
    ∀ e ∈ tr, e.size = 0 ∨ ∃ w a, ρ.spot a64 p m w = some a ∧ a.1 ≤ e.addr.toNat ∧ e.addr.toNat + e.size ≤ a.1 + a.2.1 ∧
      (e.isStore = true → a.2.2 = true)

end Frame

/-- The results that a call of an external function may have. -/
abbrev Results := String → List NistP.Edge.Val → NistP.Edge.Mem → NistP.Edge.Val × NistP.Edge.Mem → Prop
/-- A number for each call, which stands for what the call leaks. -/
abbrev Classes := String → List NistP.Edge.Val → NistP.Edge.Mem → Nat

/-- A call that has results in `E` is a call of a routine. Every state that represents it runs to a state that represents one of these results,
and the trace of the machine is a function of the class of the call and of the frame. -/
def Build.Runs (B : Build) (E : Results) (κ : Classes) : Prop :=
  ∃ T : String → Nat → Frame → List Event, ∀ f args m, f ≠ "memcmp" → (∃ r, E f args m r) →
    args.length ≤ (if B.a64 then 8 else 6) ∧ ∃ p ∈ B.asm, ∃ entry, p.labels.lookup f = some entry ∧
      (∀ p' ∈ B.asm, p'.labels.lookup f ≠ none → p' = p) ∧
      ∀ (ρ : Frame) s u, ρ.Calls B.a64 p m entry args s → ∃ r, E f args m r ∧ ρ.Returns B.a64 p m u s (T f (κ f args m) ρ) r

/-- `memcmp` of the C library is called on initialised memory, `E` has all its results, and the class determines both locations and strings. -/
def Compares (E : Results) (κ : Classes) : Prop :=
  ∃ T : Nat → List Nat × Bytes × Bytes, ∀ args m, (∃ r, E "memcmp" args m r) →
    ∃ p q a b, args = [.ptr p, .ptr q, .int a.length] ∧ m.read p a.length = cells a ∧ m.read q a.length = cells b ∧
      T (κ "memcmp" args m) = ([p.blk, p.off, q.blk, q.off], a, b) ∧ ∀ n < 2 ^ 32, (n = 0 ↔ a = b) → E "memcmp" args m (.int n, m)

/-- A call changes only writable blocks to which an argument points, and stores no pointer that C could not have stored: it is a copy, or an
argument, possibly moved within its bounds, and does not lie in an object older than its own. -/
def Derived (E : Results) : Prop :=
  ∀ f args m r, E f args m r → ∀ b o, r.2.cell b o = m.cell b o ∨ (∃ p, .ptr p ∈ args ∧ p.blk = b) ∧ m[b]?.any (·.writable) ∧
    ∀ v i, r.2.cell b o = .part v i → v.before (b + 1) ∧
      ((∃ b' o', m.cell b' o' = .part v i) ∨ v ∈ args ∨ ∃ p k, .ptr p ∈ args ∧ p.lo ≤ k ∧ k ≤ p.hi ∧ v = .ptr { p with off := k })

/-- A call has one result, which keeps the records of earlier calls, or its results may have any records. -/
def Recording (E : Results) : Prop :=
  ∀ f args m v m₁, E f args m (v, m₁) → ((∀ r, E f args m r → r = (v, m₁)) ∧ ∀ b : Nat, m₁[b]?.map (·.past) = m[b]?.map (·.past)) ∨
    ∀ m₂, (∀ b, form m₂ b = form m₁ b) → m₂.cell = m₁.cell → E f args m (v, m₂)

/-- `Calls` can be met for memories of up to 2^20 blocks of up to 2^32 bytes whose addresses are not prescribed. -/
def Build.Framed (B : Build) : Prop :=
  ∀ p ∈ B.asm, ∀ entry args (m : NistP.Edge.Mem), args.length ≤ (if B.a64 then 8 else 6) → m.size ≤ 2 ^ 20 →
    (∀ x ∈ m, x.cells.size ≤ 2 ^ 32 ∧ x.align ∣ 2 ^ 32 ∧ x.addr = none) → ∃ (ρ : Frame) (s : State), ρ.Calls B.a64 p m entry args s

/-- The event without the arguments of a call. -/
def bare : NistP.Edge.Event → NistP.Edge.Event
  | .call f _ => .call f []
  | e => e

/-- As `Steady`, where an external function leaks the class of the call in place of its arguments. -/
def Calm (P : NistP.Edge.Program) (X : Outside) (κ : Classes) (name : String) (μ : Meaning) : Prop :=
  ∃ shown : Nat → List NistP.Edge.Val → List Bytes → List NistP.Edge.Event,
    ServesWith P X (fun f args m => [.word (κ f args m)]) name μ fun n a s l => l.map bare = shown n a s

/-- Whichever of the results of the routines each call has, every function of `api` satisfies its contract and leaks no more than it allows.
The compiled C code, entered with MXCSR as in `Calls`, is trusted to make each external call in a state that satisfies `Calls`, with a frame that
depends on the trace alone. Objects to which nothing in the call points may be missing (`Witness.Join.Absent`). -/
def Build.Joined (B : Build) (api : String → Meaning → Prop) : Prop :=
  B.Framed ∧ ∃ E κ, B.Runs E κ ∧ Compares E κ ∧ Derived E ∧ Recording E ∧
    ∀ X : Outside, (∀ f args m, (∃ r, E f args m r) → ∃ r, E f args m r ∧ X f args m = some r) →
    ∀ f μ, api f μ → ∀ g, Like μ.sig g → Calm B.text X κ f { μ with sig := g }

/-- The claim about a target: `Proved`, and `Joined` for the round function of FIPS 202. -/
def Build.Holds (B : Build) (api : Perm → String → Meaning → Prop) : Prop := B.Proved api ∧ B.Joined (api Spec.Keccak.real)

end PQ
