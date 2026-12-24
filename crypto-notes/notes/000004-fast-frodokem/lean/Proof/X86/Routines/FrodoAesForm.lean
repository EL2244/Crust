import Proof.X86.Step
import Proof.Common.MemoryWords
import Proof.Frodo.Aes
import Proof.Frodo.Contracts
import Proof.Model.X86Statements
import Proof.X86.Routines.FrodoParts

/-!
# What the ten routines `frodo_aes_*` share: the definitions

A variant is the code that differs between the routines. `aes_prog` is their program with holes for
it, and `aes_form` is what `aes_run` of `FrodoAes.lean` takes of it. A record is 208 bytes of the
scratch: the Keccak state before a round, and the constant of that round. The interleaved Keccak
is a sponge that rides in a routine: its rounds run in general registers between the steps of the
product.
-/

namespace FrodoAsm.X86

open Frodo Wide

/-- The arguments of a call, the address of the code after the landing pad, and the stack
pointer. -/
structure aes_call where
  /-- The address of the code. -/
  pc : Nat
  /-- The stack pointer and the pointers. -/
  (sp out s rk xout scratch : BitVec 64)
  /-- The dimension, the count of blocks and the rate. -/
  (n blocks rate : Nat)

namespace aes_call

variable (c : aes_call)

abbrev site : site := ⟨c.pc, c.sp - 144#64, 18⟩

def args : List (BitVec 64) :=
  [c.out, c.s, c.rk, c.xout, c.scratch,
    BitVec.ofNat 64 (c.n + 2 ^ 16 * c.blocks + 2 ^ 32 * c.rate)]

def rr : List (BitVec 64 × Nat) :=
  [(c.s, 16 * c.n), (c.rk, 176), (c.out, 16 * c.n), (c.scratch, 30976 + 16 * c.n),
    (c.sp - 144#64, 144)]

def ws : List (BitVec 64 × Nat) :=
  [(c.out, 16 * c.n), (c.xout, c.blocks * c.rate), (c.scratch, 30976 + 16 * c.n),
    (c.sp - 144#64, 144)]

/-- What the parts of a variant write. -/
def own : List (BitVec 64 × Nat) := [(c.out, 16 * c.n), (c.scratch + 5248#64, 22656)]

/-- The sizes, and that the regions are apart. -/
structure ok : Prop where
  /-- The dimension and the count of blocks. -/
  size : c.n = 640 ∧ c.blocks ≤ 46 ∨ c.n = 976 ∧ c.blocks ≤ 116 ∨ c.n = 1344 ∧ c.blocks ≤ 159
  rate : c.rate = 136 ∨ c.rate = 168
  /-- The regions that are written are apart from each other. -/
  written : c.ws.Pairwise no_overlap
  /-- They are apart from the two that are only read. -/
  kept : ∀ r ∈ c.ws, no_overlap (c.s, 16 * c.n) r ∧ no_overlap (c.rk, 176) r

def key (m0 : Memory) : Nat → BitVec 128 := rkey (load_list c.rk 176 m0)

/-- The memory `m` is `m0` outside what a call writes, and holds the tables `F` and `G`. -/
structure tables (m0 m : Memory) : Prop where
  outside : agrees_outside c.ws m0 m
  F : ∀ i, i < c.n →
    load128 (c.scratch + BitVec.ofNat 64 (30720 + 16 * i)) m = aes_F (c.key m0) i
  G : ∀ j, 8 * j < c.n →
    load128 (c.scratch + BitVec.ofNat 64 (27904 + 16 * j)) m = aes_G (c.key m0) (8 * j)

end aes_call

/-- The parts of a variant. -/
structure aes_parts where
  /-- A step adds `2 ^ log` to `rdi`, and a pass after the first `advance` to the position. -/
  (log advance : Nat)
  (shape head step leave : List instruction)
  /-- The programs before the passes and at the end of each. -/
  (init fin : prog)
  /-- The vector register by way of which a word of the frame comes back. -/
  via : BitVec 5

/-- What the parts of a variant do in a call `c` from the memory `m0`. `Done` holds of the memory
after the last pass, and `Left` of the vector registers at the return. -/
structure aes_form (f : aes_parts) (c : aes_call) (m0 : Memory) (Done : Memory → Prop)
    (Left : (BitVec 5 → BitVec 512) → Prop) where
  /-- The count of passes, and of the steps of a pass. -/
  (passes steps : Nat)
  /-- The position at each pass. -/
  pos : Nat → Nat
  /-- What holds before pass `u`. -/
  Outer : Nat → (BitVec 5 → BitVec 512) → Memory → Prop
  /-- What holds before step `t` of pass `u`. -/
  Inner : Nat → Nat → (BitVec 5 → BitVec 512) → Memory → Prop
  numbers : 2 ≤ f.log ∧ f.log ≤ 5 ∧ steps * 2 ^ f.log = 2 * c.n ∧ 0 < passes ∧ passes ≤ 1344 ∧
    0 < f.advance ∧ f.advance ≤ 128 ∧ 24 * c.blocks ≤ passes * ((steps - 1) / 5) ∧ pos 0 = 0 ∧
    0 < pos 1 ∧ pos 1 ≤ 128 ∧ ∀ u, pos (u + 2) = pos (u + 1) + f.advance
  /-- Stores outside `own` keep the three conditions. -/
  stable : ∀ rs m m', agrees_outside rs m m' → (∀ r ∈ c.own, ∀ q ∈ rs, no_overlap r q) →
    (∀ u z, Outer u z m → Outer u z m') ∧ (∀ u t z, Inner u t z m → Inner u t z m') ∧
      (Done m → Done m')
  /-- The conditions do not depend on the register `via`. -/
  spare : ∀ z m a, (∀ u, Outer u z m → Outer u (upd z f.via a) m) ∧
    ∀ u t, Inner u t z m → Inner u t (upd z f.via a) m
  /-- `shape` sets four registers from `r9`. -/
  shape : ∀ v : wide_state, v.regs 9#4 = BitVec.ofNat 64 (2 * c.n) →
    reaches c.site c.rr [] (.run f.shape) v fun w =>
      w.regs 5#4 = BitVec.ofNat 64 ((steps - 1) / 5) ∧ w.regs 10#4 = 0#64 ∧
      w.regs 11#4 = BitVec.ofNat 64 (pos passes) ∧ w.regs 12#4 = BitVec.ofNat 64 (pos 1) ∧
      ∀ r, r ∉ [5#4, 10#4, 11#4, 12#4] → w.regs r = v.regs r
  init : ∀ v : wide_state, c.tables m0 v.mem → v.regs 7#4 = c.out → v.regs 6#4 = c.s →
    v.regs 2#4 = c.rk → v.regs 9#4 = BitVec.ofNat 64 (2 * c.n) → v.regs 14#4 = c.scratch →
    reaches c.site c.rr c.own f.init v fun w =>
      Outer 0 w.zmm w.mem ∧ w.regs 4#4 = v.regs 4#4 ∧ w.regs 14#4 = c.scratch
  head : ∀ (u : Nat) (v : wide_state), u < passes → c.tables m0 v.mem → Outer u v.zmm v.mem →
    v.regs 8#4 = BitVec.ofNat 64 (pos u) → v.regs 0#4 = c.rk → v.regs 14#4 = c.scratch →
    reaches c.site c.rr c.own (.run f.head) v fun w => Inner u 0 w.zmm w.mem ∧ w.regs = v.regs
  step : ∀ (u t : Nat) (v : wide_state), u < passes → t < steps → c.tables m0 v.mem →
    Inner u t v.zmm v.mem → v.regs 7#4 = BitVec.ofNat 64 (t * 2 ^ f.log) →
    v.regs 14#4 = c.scratch →
    reaches c.site c.rr c.own (.run f.step) v fun w =>
      Inner u (t + 1) w.zmm w.mem ∧ w.regs = v.regs
  fin : ∀ (u : Nat) (v : wide_state), u < passes → c.tables m0 v.mem →
    Inner u steps v.zmm v.mem → v.regs 8#4 = BitVec.ofNat 64 (pos u) → v.regs 7#4 = c.out →
    v.regs 6#4 = c.s → v.regs 1#4 = BitVec.ofNat 64 (2 * c.n) → v.regs 14#4 = c.scratch →
    reaches c.site c.rr c.own f.fin v fun w =>
      Outer (u + 1) w.zmm w.mem ∧ w.regs 4#4 = v.regs 4#4 ∧ w.regs 14#4 = c.scratch
  done : ∀ z m, Outer passes z m → Done m
  leave : ∀ v : wide_state,
    reaches c.site c.rr [] (.run f.leave) v fun w => Left w.zmm ∧ w.regs = v.regs

/-- A step and the increment of `rdi`. -/
def aes_step (f : aes_parts) : prog :=
  .seq (.run f.step) (.run [ADD (R 7) (Imm8 (BitVec.ofNat 8 (2 ^ f.log)))])

def aes_tables (o1 o2 o3 o4 : Nat) : prog :=
  .seq (.run frodo_aes_f_start) <| .seq (.loop o1 o2 <| .run frodo_aes_f) <|
  .seq (.run frodo_aes_g_start) <| .loop o3 o4 <| .run frodo_aes_g

/-- The end of a permutation: the block is written and the state goes to the first record. -/
def aes_block (s : BitVec 5) (o1 o2 : Nat) : prog :=
  .seq (.get 13 11 s) <| .seq (.get 9 12 s) <| .seq (.run frodo_ride_copy) <|
  .seq (.skip true o1 o2 <| .run frodo_ride_more) <| .seq (.run frodo_ride_next) <| .put 11 13

/-- Five steps and a round of Keccak. -/
def aes_ride (step : prog) (s : BitVec 5) (o1 o2 o3 o4 : Nat) : prog :=
  .seq step <| .seq (.run frodo_ride_theta) <|
  .seq step <| .seq (.run frodo_ride_rho0) <| .seq (.run frodo_ride_chi0) <|
    .seq (.run frodo_ride_rho1) <|
  .seq step <| .seq (.run frodo_ride_chi1) <| .seq (.run frodo_ride_rho2) <|
  .seq step <| .seq (.run frodo_ride_chi2) <| .seq (.run frodo_ride_rho3) <|
    .seq (.run frodo_ride_chi3) <|
  .seq step <| .seq (.run frodo_ride_rho4) <| .seq (.run frodo_ride_chi4) <|
  .seq (.run frodo_ride_end) <| .seq (.skip true o1 o2 (aes_block s o3 o4)) <|
  .run frodo_aes_compare

def aes_pass (f : aes_parts) (o1 o2 o3 o4 o5 o6 o7 o8 : Nat) : prog :=
  .seq (.get 8 7 f.via) <| .seq (.get 0 16 f.via) <| .seq (.run f.head) <|
  .seq (.get 6 17 f.via) <| .seq (.get 9 9 f.via) <| .seq (.get 10 10 f.via) <|
  .seq (.run frodo_aes_count) <| .seq (.put 9 9) <|
  .seq (.run [SHL (R 15) (Imm8 (BitVec.ofNat 8 f.log))]) <|
  .seq (.run frodo_aes_compare) <|
  .seq (.skip false o1 o2 <| .loop o1 o2 <| aes_ride (aes_step f) f.via o3 o4 o5 o6) <|
  .seq (.put 17 6) <| .seq (.get 15 13 f.via) <|
  .seq (.loop o7 o8 <| .seq (aes_step f) <| .run frodo_aes_compare) <|
  .seq (.get 8 7 f.via) <| .seq (.get 7 6 f.via) <| .seq (.get 6 15 f.via) <|
  .seq (.get 1 13 f.via) <| .seq f.fin <|
  .seq (.get 8 7 f.via) <| .seq (.get 10 14 f.via) <| .seq (.get 11 8 f.via) <|
  .seq (.run [ADD (R 8) (R 10), MOV (E 10) (Imm32 (BitVec.ofNat 32 f.advance))]) <|
  .seq (.put 7 8) <| .seq (.put 14 10) <| .run frodo_aes_last

def aes_prog (f : aes_parts) (t1 t2 t3 t4 o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 : Nat) : prog :=
  .seq (.run frodo_aes_enter) <| .seq (.put 0 3) <| .seq (.put 1 5) <| .seq (.put 2 12) <|
  .seq (.put 3 13) <| .seq (.put 4 14) <| .seq (.put 5 15) <|
  .seq (.run frodo_aes_unpack) <| .seq (.run f.shape) <|
  .seq (.put 6 7) <| .seq (.put 7 10) <| .seq (.put 8 11) <| .seq (.put 9 3) <|
  .seq (.put 10 5) <| .seq (.put 11 1) <| .seq (.put 12 0) <| .seq (.put 13 9) <|
  .seq (.put 14 12) <| .seq (.put 15 6) <| .seq (.put 16 2) <| .seq (.put 17 14) <|
  .seq (.run frodo_aes_constants) <| .seq (aes_tables t1 t2 t3 t4) <| .seq f.init <|
  .seq (.loop o0 o9 <| aes_pass f o1 o2 o3 o4 o5 o6 o7 o8) <|
  .seq (.get 3 0 f.via) <| .seq (.get 5 1 f.via) <| .seq (.get 12 2 f.via) <|
  .seq (.get 13 3 f.via) <| .seq (.get 14 4 f.via) <| .seq (.get 15 5 f.via) <|
  .seq (.run frodo_aes_leave) <| .run f.leave

/-- The state of the sponge after `g` rounds in all, from the state `A`: the record that `at_`
points to, the constants, the blocks that are written, and the two words of the frame. -/
structure aes_rider (c : aes_call) (A : List (BitVec 64)) (g : Nat) (at_ : BitVec 64)
    (m : Memory) : Prop where
  pointer : at_ = c.scratch + BitVec.ofNat 64 (208 * (g % 24))
  state : ∀ l, l < 25 → load64 (c.scratch + BitVec.ofNat 64 (208 * (g % 24) + 8 * l)) m =
    nth l (Keccak.keccak (g % 24) (iter_p A (g / 24)))
  constants : ∀ r, r < 24 →
    load64 (c.scratch + BitVec.ofNat 64 (208 * r + 200)) m = Keccak.round_constant r
  blocks : ∀ b l, b < g / 24 → 8 * l < c.rate →
    load64 (c.xout + BitVec.ofNat 64 (b * c.rate + 8 * l)) m = nth l (iter_p A (b + 1))
  /-- The pointer to the next block. -/
  next : c.site.slot m 11 = c.xout + BitVec.ofNat 64 (g / 24 * c.rate)
  rate : c.site.slot m 12 = BitVec.ofNat 64 c.rate

end FrodoAsm.X86
