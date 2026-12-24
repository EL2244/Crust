import Isa.Fetch
import Isa.A64.Abi
import Spec.Basic

/-!
# A call of a routine

The machine is that of note 000015: `runM` fetches and decodes the bytes in its memory, and each step
gives an event with the address of the instruction, the address, size and direction of its access
to memory, and the words that the observer is shown.
-/

namespace FrodoAsm

open Isa Isa.Core

/-- The rules of the observer, beside the addresses of instructions and accesses: all those of note
000015 but `reload`, `vectorMul`, `dot` and `highHalves`. -/
def watched : Observer :=
  [.prefetch, .bitMask, .accessMask, .predicate, .stringStore, .division, .urshr, .fmov, .shiftCount,
    .pushed, .branch]

/-- A calling convention. -/
structure Convention where
  fetch : Mem → Env
  /-- The alignment of code. -/
  align : Nat
  /-- The alignment of the stack pointer at a call. -/
  stack : Nat
  sp : Loc
  arg : Nat → Loc
  /-- The return address at a call. -/
  link : State → W
  /-- The bytes at the stack pointer that hold it, which the return gives up. -/
  pop : Nat
  /-- The registers and flags that a callee may change, but for the stack pointer. -/
  scratch : Loc → Bool

def flag (l : Loc) : Bool := Loc.cf ≤ l && l ≤ Loc.of

/-- System V: rax, rcx, rdx, rsi, rdi, r8 to r11, the flags and the vector registers. -/
def X86.convention : Convention where
  fetch := X86.fetch
  align := 1
  stack := 1
  sp := rsp
  arg := argReg
  link s := s.mem.word (s.reg rsp) 8 0
  pop := 8
  scratch l := [0, 1, 2, 6, 7, 8, 9, 10, 11].contains l || flag l || Loc.v 0 0 ≤ l && l < Loc.count

/-- AAPCS64: x0 to x17, the flags, and the vector registers but for d8 to d15. -/
def Arm.convention : Convention where
  fetch := A64.fetch
  align := 4
  stack := 16
  sp := A64.spLoc
  arg := A64.argReg
  link s := s.reg A64.link
  pop := 0
  scratch l := flag l || (List.range 18).any (l == A64.xLoc ·) ||
    (List.range 32).any fun n => (List.range 4).any fun k => l == Loc.v n k && !(k == 0 && 8 ≤ n && n ≤ 15)

/-- `bti c`, which the crate puts in the word before each aarch64 routine. -/
def Arm.landing : List Byte := [0x5f, 0x24, 0x03, 0xd5]

/-- A routine with its landing pad, where a call enters. -/
def Arm.entry (mc : List Byte) : List Byte := Arm.landing ++ mc

/-- Each store is inside a region of `wr`, and each other access inside one of `rd`. -/
def inbounds (es : List Event) (rd wr : List (W × Nat)) : Prop :=
  ∀ e ∈ es, e.size ≠ 0 → ∃ r ∈ if e.isStore then wr else rd,
    inside (e.addr, e.size) (r.1, r.2)

/-- A call of the code `mc` at `pc`, from a memory that has `pre`, returns to `ra` in a state and with
events that have `post`, whatever values `u` the undefined results take. Each of its steps is in the
code. It changes the regions `ws` and the registers that the convention allows. -/
def call (c : Convention) (mc : List Byte) (pc sp ra : W) (args : List W) (ws : List (W × Nat))
    (pre : Mem → Prop) (post : State → List Event → Prop) : Prop :=
  ∀ s u, s.mem.bytes pc mc.length = mc → pc.toNat % c.align = 0 → sp.toNat % c.stack = 0 →
    s.rip = pc → s.reg c.sp = sp → c.link s = ra →
    (List.range args.length).map (fun i => s.reg (c.arg i)) = args → pre s.mem →
    ∃ n s' es, runM c.fetch watched n u s = some (s', es) ∧
      (∀ e ∈ es, (e.rip - pc).toNat < mc.length) ∧
      s'.rip = ra ∧ s'.reg c.sp = sp + BitVec.ofNat 64 c.pop ∧
      (∀ l, l ≠ c.sp → c.scratch l = false → s'.reg l = s.reg l) ∧
      (∀ a, (∀ r ∈ ws, no_overlap (a, 1) r) → s'.mem a = s.mem a) ∧
      post s' es

variable (c : Convention) (mc : List Byte) (pc sp ra : W) (args : List W)

/-- The regions `ws` that a call writes are apart from the code, from the slot of the return
address, from each other and from the regions `ro` that it only reads. -/
def separate (ro ws : List (W × Nat)) : Prop :=
  ws.Pairwise no_overlap ∧
    ∀ w ∈ ws, ∀ r ∈ (pc, mc.length) :: (sp, c.pop) :: ro, no_overlap r w

/-- A call returns with registers and a memory that have `post`. -/
def call_correct (ws : List (W × Nat)) (pre : Mem → Prop) (post : (Loc → W) → Mem → Prop) : Prop :=
  call c mc pc sp ra args ws pre fun s _ => post s.reg s.mem

/-- A call from any memory has the events `evs`. Each store is inside a region of `ws`, and each
load inside a region of `rd` or the slot of the return address. -/
def call_safe (rd ws : List (W × Nat)) (evs : List Event) : Prop :=
  call c mc pc sp ra args ws (fun _ => True) fun _ es =>
    es = evs ∧ inbounds es ((sp, c.pop) :: rd) ws

end FrodoAsm
