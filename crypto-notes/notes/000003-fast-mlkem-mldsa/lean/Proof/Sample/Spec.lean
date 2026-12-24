import Proof.Routine.Statement
/-!
# The statement about a rejection sampler

The arguments are the output, the input bytes, the number of blocks (unless the routine always takes one block) and the
number of entries already in the output.
-/
namespace PQ.Sample
open Isa Isa.Core X86

/-- Which candidates are accepted, and what is stored for them. -/
inductive Rule where
  | below (q : Nat)                    -- candidates below q, unchanged
  | table (t : List (Option Nat))      -- by a table indexed by the candidate
  deriving Repr, Inhabited

def Rule.take : Rule → Nat → Option Nat
  | .below q, x => if x < q then some x else none
  | .table t, x => t.getD x none

structure Shape where
  a64 : Bool
  /-- Candidate `t` is the `bits` bits from bit `stride * t` of the input. -/
  stride : Nat
  bits : Nat
  rule : Rule
  /-- Size in bytes of an entry of the output. -/
  entry : Nat
  /-- Size in bytes of a block, and the maximum number of blocks in a call; 0 for a routine without that argument. -/
  block : Nat
  blocks : Nat
  /-- Bytes past the 256 entries that may be overwritten, and bytes past the input that may be read. -/
  spare : Nat
  over : Nat
  /-- If set, the trace depends only on `shown`; otherwise nothing is claimed of it. -/
  timed : Bool
  /-- The input is public: the trace may also depend on the candidates. -/
  known : Bool
  deriving Repr, Inhabited

def number : List Byte → Nat
  | [] => 0
  | b :: r => b.toNat + 256 * number r

namespace Shape
variable (g : Shape)

def candidate (bs : List Byte) (t : Nat) : Nat := (number bs >>> (g.stride * t)) % 2 ^ g.bits
def candidates (bs : List Byte) : List Nat := (List.range (8 * bs.length / g.stride)).map (g.candidate bs)
def verdicts (bs : List Byte) : List (Option Nat) := (List.range (8 * bs.length / g.stride)).map fun t => g.rule.take (g.candidate bs t)
def accepted (bs : List Byte) : List Nat := (g.verdicts bs).filterMap id
def pattern (bs : List Byte) : List Bool := (g.verdicts bs).map (·.isSome)

def sig : Sig := { a64 := g.a64, params := [] }
def out (s : State) : W := s.reg (g.sig.arg 0)
def inp (s : State) : W := s.reg (g.sig.arg 1)
def many (s : State) : Nat := if g.blocks = 0 then 1 else (s.reg (g.sig.arg 2)).toNat
def count (s : State) : Nat := (s.reg (g.sig.arg (if g.blocks = 0 then 2 else 3))).toNat
def room : Nat := 256 * g.entry + g.spare
def bytes (s : State) : List Byte := s.mem.bytes (g.inp s) (g.block * g.many s)
def back (s : State) : W := if g.a64 then s.reg A64.link else s.mem.word (s.reg g.sig.sp) 8 0
def entries (m : Mem) (a : W) (n : Nat) : List Nat := (List.range n).map fun j => m.readNat (a + BitVec.ofNat 64 (g.entry * j)) g.entry

/-- What may be read: the input, and on x86-64 the return address. -/
def Readable (s : State) (a : W) (n : Nat) : Prop :=
  ((g.inp s).toNat ≤ a.toNat ∧ a.toNat + n ≤ (g.inp s).toNat + g.block * g.many s + g.over) ∨
    (g.a64 = false ∧ a = s.reg g.sig.sp ∧ n = 8)

structure Pre (env : Env) (p : Program) (entry : Nat) (s : State) : Prop where
  rip : s.rip = env.sym (.code entry)
  many : 1 ≤ g.many s ∧ g.many s ≤ max 1 g.blocks
  count : g.count s < 256
  control : g.a64 = false → s.reg Loc.mxcsr = 0x1fbf
  low : (g.out s).toNat < 2 ^ 64 - 2 ^ 16 ∧ (g.inp s).toNat < 2 ^ 64 - 2 ^ 16 ∧ (s.reg g.sig.sp).toNat < 2 ^ 64 - 2 ^ 16
  apart : Apart (g.inp s) (g.block * g.many s + g.over) (g.out s) g.room ∧
    (g.a64 = false → Apart (s.reg g.sig.sp) 8 (g.out s) g.room)
  data : ∀ j d, p.data[j]? = some d →
    (env.sym (.data j)).toNat % d.align = 0 ∧ (env.sym (.data j)).toNat + d.size ≤ 2 ^ 64 ∧
    (∀ o, o < d.size → s.mem (env.sym (.data j) + BitVec.ofNat 64 o) = byteOf d.words o) ∧
    Apart (env.sym (.data j)) d.size (g.out s) g.room

/-- The accepted values are appended to the existing entries, up to 256 in all; the number of entries is returned. -/
structure Post (s s' : State) : Prop where
  rip : s'.rip = g.back s
  sp : s'.reg g.sig.sp = s.reg g.sig.sp + if g.a64 then 0 else 8
  kept : ∀ l, l ∈ g.sig.saved ++ g.sig.fixed ∨ Loc.count ≤ l ∨ (g.a64 = false ∧ l = Loc.mxcsr) → s'.reg l = s.reg l
  value : (s'.reg g.sig.value).toNat = min 256 (g.count s + (g.accepted (g.bytes s)).length)
  result : g.entries s'.mem (g.out s) (s'.reg g.sig.value).toNat =
    (g.entries s.mem (g.out s) (g.count s) ++ g.accepted (g.bytes s)).take 256
  mem : ∀ a, ¬ Within a (g.out s) g.room → s'.mem a = s.mem a

def Safe (env : Env) (p : Program) (s : State) (e : Event) : Prop :=
  e.size = 0 ∨
  (e.isStore = true ∧ (g.out s).toNat ≤ e.addr.toNat ∧ e.addr.toNat + e.size ≤ (g.out s).toNat + g.room) ∨
  (e.isStore = false ∧ (g.Readable s e.addr e.size ∨ ∃ j d, p.data[j]? = some d ∧
    (env.sym (.data j)).toNat ≤ e.addr.toNat ∧ e.addr.toNat + e.size ≤ (env.sym (.data j)).toNat + d.size))

/-- What an observer may know. -/
def shown (s : State) : List W × Nat × Nat × List Bool × List Nat :=
  ([g.out s, g.inp s, s.reg g.sig.sp, g.back s], g.many s, g.count s, g.pattern (g.bytes s),
    if g.known then g.candidates (g.bytes s) else [])

end Shape

def Samples (p : Program) (name : String) (g : Shape) : Prop :=
  ∃ entry, p.labels.lookup name = some entry ∧
    ∀ env, Loaded env p → ∃ T : List W × Nat × Nat × List Bool × List Nat → List Event, ∀ s u, g.Pre env p entry s →
      ∃ n s' tr, run env n u s = some (s', tr) ∧ g.Post s s' ∧ (∀ e ∈ tr, g.Safe env p s e) ∧
        (g.timed = true → tr = T (g.shown s))

end PQ.Sample
