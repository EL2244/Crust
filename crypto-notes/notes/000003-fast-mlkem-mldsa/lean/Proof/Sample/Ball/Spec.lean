import Proof.Routine.Statement
import Proof.Math.DsaBall
/-!
# The statement about the routine for the challenge

The arguments are the output (64 entries of two bytes), the bytes, their number and τ.  All data are public.
-/
namespace PQ.Sample.Ball
open Isa Isa.Core X86

structure Call where
  a64 : Bool
  len : Nat
  tau : Nat

namespace Call
variable (g : Call)

def sig : Sig := { a64 := g.a64, params := [] }
def out (s : State) : W := s.reg (g.sig.arg 0)
def inp (s : State) : W := s.reg (g.sig.arg 1)
def bytes (s : State) : List Byte := s.mem.bytes (g.inp s) g.len
def back (s : State) : W := if g.a64 then s.reg A64.link else s.mem.word (s.reg g.sig.sp) 8 0
def offsets (m : Mem) (a : W) : List Nat := (List.range g.tau).map fun j => m.readNat (a + BitVec.ofNat 64 (2 * j)) 2

/-- What may be read: the input, and on x86-64 the return address. -/
def Readable (s : State) (a : W) (n : Nat) : Prop :=
  ((g.inp s).toNat ≤ a.toNat ∧ a.toNat + n ≤ (g.inp s).toNat + g.len) ∨ (g.a64 = false ∧ a = s.reg g.sig.sp ∧ n = 8)

structure Pre (env : Env) (p : Program) (entry : Nat) (s : State) : Prop where
  rip : s.rip = env.sym (.code entry)
  len : s.reg (g.sig.arg 2) = BitVec.ofNat 64 g.len
  tau : s.reg (g.sig.arg 3) = BitVec.ofNat 64 g.tau
  control : g.a64 = false → s.reg Loc.mxcsr = 0x1fbf
  low : (g.out s).toNat < 2 ^ 64 - 2 ^ 16 ∧ (g.inp s).toNat < 2 ^ 64 - 2 ^ 16 ∧ (s.reg g.sig.sp).toNat < 2 ^ 64 - 2 ^ 16
  apart : Apart (g.inp s) g.len (g.out s) 128 ∧ (g.a64 = false → Apart (s.reg g.sig.sp) 8 (g.out s) 128)
  data : ∀ j d, p.data[j]? = some d →
    (env.sym (.data j)).toNat % d.align = 0 ∧ (env.sym (.data j)).toNat + d.size ≤ 2 ^ 64 ∧
    (∀ o, o < d.size → s.mem (env.sym (.data j) + BitVec.ofNat 64 o) = byteOf d.words o) ∧
    Apart (env.sym (.data j)) d.size (g.out s) 128

/-- 1 and the offsets of the challenge, or 0 if the bytes do not suffice. -/
structure Post (s s' : State) : Prop where
  rip : s'.rip = g.back s
  sp : s'.reg g.sig.sp = s.reg g.sig.sp + if g.a64 then 0 else 8
  kept : ∀ l, l ∈ g.sig.saved ++ g.sig.fixed ∨ Loc.count ≤ l ∨ (g.a64 = false ∧ l = Loc.mxcsr) → s'.reg l = s.reg l
  result : match Math.Dsa.challenge g.tau (g.bytes s) with
    | some os => s'.reg g.sig.value = 1 ∧ g.offsets s'.mem (g.out s) = os
    | none => s'.reg g.sig.value = 0
  mem : ∀ a, ¬ Within a (g.out s) 128 → s'.mem a = s.mem a

def Safe (env : Env) (p : Program) (s : State) (e : Event) : Prop :=
  e.size = 0 ∨
  (e.isStore = true ∧ (g.out s).toNat ≤ e.addr.toNat ∧ e.addr.toNat + e.size ≤ (g.out s).toNat + 128) ∨
  (e.isStore = false ∧ (g.Readable s e.addr e.size ∨ ∃ j d, p.data[j]? = some d ∧
    (env.sym (.data j)).toNat ≤ e.addr.toNat ∧ e.addr.toNat + e.size ≤ (env.sym (.data j)).toNat + d.size))

/-- What an observer may know. -/
def shown (s : State) : List W × List Byte := ([g.out s, g.inp s, s.reg g.sig.sp, g.back s], g.bytes s)

end Call

def Draws (p : Program) (name : String) (g : Call) : Prop :=
  ∃ entry, p.labels.lookup name = some entry ∧ ∀ env, Loaded env p → ∃ T : List W × List Byte → List Event, ∀ s u, g.Pre env p entry s →
    ∃ n s', run env n u s = some (s', T (g.shown s)) ∧ g.Post s s' ∧ ∀ e ∈ T (g.shown s), g.Safe env p s e

/-- The calls that ML-DSA makes. -/
def Challenges (p : Program) (name : String) (a64 : Bool) : Prop :=
  ∀ len ∈ [136, 272], ∀ tau ∈ [39, 49, 60], Draws p name ⟨a64, len, tau⟩

end PQ.Sample.Ball
