import Spec.Call

/-!
# The stack pointer during a call

A `_SAFE` claim lets a call load and store in a frame of `k` bytes below the stack pointer `sp` of
the call. A signal may arrive between any two instructions, and its handler writes below the stack
pointer of that moment. `frame_held` says that the frame is never there while it is in use: from the
first access or branch of a call to the last before the return, the stack pointer is `sp - k`, the
low end of the frame, and before and after it is that or `sp`.
-/

namespace FrodoAsm

open Isa Isa.Core

/-- No step is at the address `last`, and none stores into `code`. -/
def before_last (code : W × Nat) (last : W) (es : List Event) : Prop :=
  ∀ e ∈ es, e.rip ≠ last ∧ (e.isStore = true → no_overlap code (e.addr, e.size))

/-- No step accesses memory or branches. -/
def quiet (es : List Event) : Prop := ∀ e ∈ es, e.size = 0 ∧ e.leaks = []

/-- The code `mc` ends with the return `ret`. At each step of a run up to there, the stack pointer is
`k` below that of the call. Or it is that of the call, and the run is quiet up to and with this step,
or from this step on. At the return it is that of the call. -/
def frame_held (c : Convention) (ret mc : List Byte) (k : Nat) : Prop :=
  ret <:+ mc ∧
  ∀ (s : State) (last : W), last = s.rip + BitVec.ofNat 64 (mc.length - ret.length) →
    s.mem.bytes s.rip mc.length = mc → s.rip.toNat % c.align = 0 →
    ∀ n u t es, runM c.fetch watched n u s = some (t, es) → before_last (s.rip, mc.length) last es →
      (t.rip = last → t.reg c.sp = s.reg c.sp) ∧
      ∀ v t' e, t.rip ≠ last → stepM c.fetch watched v t = some (t', e) →
        t.reg c.sp = s.reg c.sp - BitVec.ofNat 64 k ∨
        t.reg c.sp = s.reg c.sp ∧ (quiet (es ++ [e]) ∨
          ∀ m w t'' fs, runM c.fetch watched m w t = some (t'', fs) →
            before_last (s.rip, mc.length) last fs → quiet fs)

def X86.stack_held : List Byte → Nat → Prop := frame_held X86.convention [0xc3]

def Arm.stack_held : List Byte → Nat → Prop :=
  frame_held Arm.convention [0xc0, 0x03, 0x5f, 0xd6]

end FrodoAsm
