import Spec.Call
import Spec.X86Tables

/-!
# The statements of the x86-64 routines

For each function of `code/src/frodo/kernel.rs` that calls an x86-64 routine, and for
`kernel_permute` and `kernel_permute_pair` of `code/src/sha3/mod.rs`, a statement of correctness and
one of safety for the code `mc`. The first has the `requires` and the `ensures` of the function. It
also assumes that the regions are `separate`, and that a Keccak table that the routine reads holds
its constants. In the second the events of a call are a function of its arguments, its address, the
stack pointer and the return address. `Left` is what a variant leaves in the vector registers.
-/

namespace FrodoAsm.Spec.X86

open Keccak Frodo FrodoAsm.X86 Isa.Core

/-- The vector registers 16 to 31 are zero. -/
def high_zero (z : Loc → BitVec 64) : Prop :=
  ∀ n lane, 16 ≤ n → n < 32 → lane < 8 → z (Loc.v n lane) = 0

/-- A call replaces each word by its sample. -/
def sample_correct (mc : List (BitVec 8)) : Prop :=
  ∀ (x table : BitVec 64) (len : Nat) (X T : List (BitVec 8))
    (pc sp ra : BitVec 64),
    0 < len ∧ len % 128 = 0 →
    separate convention mc pc sp [(table, 24)]
      [(x, len)] →
    call_correct convention mc pc sp ra
      [x, table, BitVec.ofNat 64 len]
      [(x, len)]
      (fun m => m.bytes x len = X ∧ m.bytes table 24 = T ∧
        ∀ i, i < 12 → word T i ≤ 32767)
      (fun _ m => samples T X (m.bytes x len))

def sample_safe (mc : List (BitVec 8)) : Prop :=
  ∃ trace_of : List (BitVec 64) → BitVec 64 → BitVec 64 → BitVec 64 → List Event,
  ∀ (x table : BitVec 64) (len : Nat)
    (pc sp ra : BitVec 64) (args : List (BitVec 64)),
    0 < len ∧ len % 128 = 0 →
    separate convention mc pc sp [(table, 24)]
      [(x, len)] →
    args =
      [x, table, BitVec.ofNat 64 len] →
    call_safe convention mc pc sp ra args
      [(table, 24), (x, len)]
      [(x, len)]
      (trace_of args pc sp ra)

/-- A call writes the product of `count` stored rows with `S`. -/
def rows_as_correct (mc : List (BitVec 8))
    (Left : (Loc → BitVec 64) → Prop) : Prop :=
  ∀ (out s rows : BitVec 64) (n stride count : Nat) (S A : List (BitVec 8))
    (pc sp ra : BitVec 64),
    valid_n n ∧ (count = 4 ∨ count = 8) ∧ 2 * n ≤ stride ∧ stride ≤ 4096 →
    separate convention mc pc sp [(s, 16 * n), (rows, count * stride)]
      [(out, 16 * count)] →
    call_correct convention mc pc sp ra
      [out, s, rows, BitVec.ofNat 64 n, BitVec.ofNat 64 stride, BitVec.ofNat 64 count]
      [(out, 16 * count)]
      (fun m => m.bytes s (16 * n) = S ∧ m.bytes rows (count * stride) = A)
      (fun z m => Left z ∧
        is_as n (stored A stride) 0 count S (m.bytes out (16 * count)))

def rows_as_safe (mc : List (BitVec 8)) : Prop :=
  ∃ trace_of : List (BitVec 64) → BitVec 64 → BitVec 64 → BitVec 64 → List Event,
  ∀ (out s rows : BitVec 64) (n stride count : Nat)
    (pc sp ra : BitVec 64) (args : List (BitVec 64)),
    valid_n n ∧ (count = 4 ∨ count = 8) ∧ 2 * n ≤ stride ∧ stride ≤ 4096 →
    separate convention mc pc sp [(s, 16 * n), (rows, count * stride)]
      [(out, 16 * count)] →
    args =
      [out, s, rows, BitVec.ofNat 64 n, BitVec.ofNat 64 stride, BitVec.ofNat 64 count] →
    call_safe convention mc pc sp ra args
      [(s, 16 * n), (rows, count * stride)]
      [(out, 16 * count)]
      (trace_of args pc sp ra)

/-- A variant that takes `count` stored rows adds their product with `count` columns of `S`. -/
def rows_sa_correct (mc : List (BitVec 8)) (count : Nat)
    (Left : (Loc → BitVec 64) → Prop) : Prop :=
  ∀ (out s rows : BitVec 64) (first n stride : Nat) (S A B : List (BitVec 8))
    (pc sp ra : BitVec 64),
    valid_n n ∧ first + count ≤ n ∧ 2 * n ≤ stride ∧ stride ≤ 4096 →
    separate convention mc pc sp [(s, 16 * n), (rows, count * stride)]
      [(out, 16 * n)] →
    call_correct convention mc pc sp ra
      [out, s + BitVec.ofNat 64 (2 * first), rows, BitVec.ofNat 64 n, BitVec.ofNat 64 stride]
      [(out, 16 * n)]
      (fun m => m.bytes s (16 * n) = S ∧ m.bytes rows (count * stride) = A ∧
        m.bytes out (16 * n) = B)
      (fun z m => Left z ∧
        adds_rows false n (stored A stride) first count S B
        (m.bytes out (16 * n)))

def rows_sa_safe (mc : List (BitVec 8)) (count : Nat) : Prop :=
  ∃ trace_of : List (BitVec 64) → BitVec 64 → BitVec 64 → BitVec 64 → List Event,
  ∀ (out s rows : BitVec 64) (first n stride : Nat)
    (pc sp ra : BitVec 64) (args : List (BitVec 64)),
    valid_n n ∧ first + count ≤ n ∧ 2 * n ≤ stride ∧ stride ≤ 4096 →
    separate convention mc pc sp [(s, 16 * n), (rows, count * stride)]
      [(out, 16 * n)] →
    args =
      [out, s + BitVec.ofNat 64 (2 * first), rows, BitVec.ofNat 64 n, BitVec.ofNat 64 stride] →
    call_safe convention mc pc sp ra args
      [(s, 16 * n), (rows, count * stride), (out, 16 * n)]
      [(out, 16 * n)]
      (trace_of args pc sp ra)

/-- A variant that writes `L` rows and uses `k` bytes of stack leaves in each row the first blocks
of SHAKE128 of the row's input. -/
def shake_rows_correct (mc : List (BitVec 8)) (L k : Nat)
    (Left : (Loc → BitVec 64) → Prop) : Prop :=
  ∀ (out seed rc : BitVec 64) (first blocks stride : Nat) (D : List (BitVec 8))
    (pc sp ra : BitVec 64),
    1 ≤ blocks ∧ blocks ≤ 16 ∧ 168 * blocks + 8 ≤ stride ∧ stride ≤ 4096 ∧ first + L ≤ 0x10000 →
    separate convention mc pc sp [(seed, 16), (rc, 192)]
      [(out, L * stride), (sp - BitVec.ofNat 64 k, k)] →
    call_correct convention mc pc sp ra
      [out, seed, rc, BitVec.ofNat 64 first, BitVec.ofNat 64 blocks, BitVec.ofNat 64 stride]
      [(out, L * stride), (sp - BitVec.ofNat 64 k, k)]
      (fun m => m.bytes seed 16 = D ∧ memory_words rc 24 m = round_constants)
      (fun z m => Left z ∧
        ∀ r, r < L →
        subrange (m.bytes out (L * stride)) (r * stride) (r * stride + 168 * blocks) =
          shake128 (row_input D (first + r)) (168 * blocks))

def shake_rows_safe (mc : List (BitVec 8)) (L k : Nat) : Prop :=
  ∃ trace_of : List (BitVec 64) → BitVec 64 → BitVec 64 → BitVec 64 → List Event,
  ∀ (out seed rc : BitVec 64) (first blocks stride : Nat)
    (pc sp ra : BitVec 64) (args : List (BitVec 64)),
    1 ≤ blocks ∧ blocks ≤ 16 ∧ 168 * blocks + 8 ≤ stride ∧ stride ≤ 4096 ∧ first + L ≤ 0x10000 →
    separate convention mc pc sp [(seed, 16), (rc, 192)]
      [(out, L * stride), (sp - BitVec.ofNat 64 k, k)] →
    args =
      [out, seed, rc, BitVec.ofNat 64 first, BitVec.ofNat 64 blocks, BitVec.ofNat 64 stride] →
    call_safe convention mc pc sp ra args
      [(seed, 16), (rc, 192), (out, L * stride), (sp - BitVec.ofNat 64 k, k)]
      [(out, L * stride), (sp - BitVec.ofNat 64 k, k)]
      (trace_of args pc sp ra)

/-- A call absorbs into the first state if `rin` is not zero, writes the output of the second if
`rout` is not zero, and permutes the second once for each block. -/
def sponge2_correct (mc : List (BitVec 8)) : Prop :=
  ∀ (st table input out : BitVec 64) (blocks rin rout : Nat) (A : List (BitVec 64))
    (P : List (BitVec 8)) (pc sp ra : BitVec 64),
    1 ≤ blocks ∧ blocks ≤ 1024 ∧ (rin = 0 ∨ rin = 136 ∨ rin = 168) ∧
      (rout = 0 ∨ rout = 136 ∨ rout = 168) →
    separate convention mc pc sp [(table, 1088), (input, blocks * rin)]
      [(st, 400), (out, blocks * rout)] →
    call_correct convention mc pc sp ra
      [st, table, input, out, BitVec.ofNat 64 blocks, BitVec.ofNat 64 (rin + 2 ^ 16 * rout)]
      [(st, 400), (out, blocks * rout)]
      (fun m => memory_words st 50 m = A ∧ m.bytes input (blocks * rin) = P ∧
        memory_words table 136 m = sponge2_table)
      (fun z m => high_zero z ∧
        (rin ≠ 0 → group (memory_words st 50 m) 0 = absorb_blocks (group A 0) P rin) ∧
        (rout ≠ 0 →
          m.bytes out (blocks * rout) = squeezed (group A 1) rout (blocks * rout)) ∧
        group (memory_words st 50 m) 1 = iter_p (group A 1) blocks)

def sponge2_safe (mc : List (BitVec 8)) : Prop :=
  ∃ trace_of : List (BitVec 64) → BitVec 64 → BitVec 64 → BitVec 64 → List Event,
  ∀ (st table input out : BitVec 64) (blocks rin rout : Nat)
    (pc sp ra : BitVec 64) (args : List (BitVec 64)),
    1 ≤ blocks ∧ blocks ≤ 1024 ∧ (rin = 0 ∨ rin = 136 ∨ rin = 168) ∧
      (rout = 0 ∨ rout = 136 ∨ rout = 168) →
    separate convention mc pc sp [(table, 1088), (input, blocks * rin)]
      [(st, 400), (out, blocks * rout)] →
    args =
      [st, table, input, out, BitVec.ofNat 64 blocks, BitVec.ofNat 64 (rin + 2 ^ 16 * rout)] →
    call_safe convention mc pc sp ra args
      [(table, 1088), (input, blocks * rin), (st, 400)]
      [(st, 400), (out, blocks * rout)]
      (trace_of args pc sp ra)

/-- `aes_as` and `aes_sa`, where `product` is `aes_as_product` or `aes_sa_product`. Beside the
product a call squeezes `blocks` blocks from the state at the start of `scratch`. -/
def aes_correct (mc : List (BitVec 8))
    (product : Nat → List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → Prop)
    (Left : (Loc → BitVec 64) → Prop) : Prop :=
  ∀ (out s rk xout scratch : BitVec 64) (n blocks rate : Nat) (S K T : List (BitVec 8))
    (pc sp ra : BitVec 64),
    valid_n n ∧ (rate = 136 ∨ rate = 168) ∧ blocks ≤ riding_blocks n →
    separate convention mc pc sp [(s, 16 * n), (rk, 176)]
      [(out, 16 * n), (xout, blocks * rate), (scratch, 30976 + 16 * n), (sp - 144#64, 144)] →
    call_correct convention mc pc sp ra
      [out, s, rk, xout, scratch, BitVec.ofNat 64 (n + 2 ^ 16 * blocks + 2 ^ 32 * rate)]
      [(out, 16 * n), (xout, blocks * rate), (scratch, 30976 + 16 * n), (sp - 144#64, 144)]
      (fun m => m.bytes s (16 * n) = S ∧ m.bytes rk 176 = K ∧
        m.bytes scratch (30976 + 16 * n) = T)
      (fun z m => Left z ∧
        product n K S (m.bytes out (16 * n)) ∧
        m.bytes xout (blocks * rate) = squeezed (lanes_of T) rate (blocks * rate))

def aes_safe (mc : List (BitVec 8)) : Prop :=
  ∃ trace_of : List (BitVec 64) → BitVec 64 → BitVec 64 → BitVec 64 → List Event,
  ∀ (out s rk xout scratch : BitVec 64) (n blocks rate : Nat)
    (pc sp ra : BitVec 64) (args : List (BitVec 64)),
    valid_n n ∧ (rate = 136 ∨ rate = 168) ∧ blocks ≤ riding_blocks n →
    separate convention mc pc sp [(s, 16 * n), (rk, 176)]
      [(out, 16 * n), (xout, blocks * rate), (scratch, 30976 + 16 * n), (sp - 144#64, 144)] →
    args =
      [out, s, rk, xout, scratch, BitVec.ofNat 64 (n + 2 ^ 16 * blocks + 2 ^ 32 * rate)] →
    call_safe convention mc pc sp ra args
      [(s, 16 * n), (rk, 176),
        (out, 16 * n), (scratch, 30976 + 16 * n), (sp - 144#64, 144)]
      [(out, 16 * n), (xout, blocks * rate), (scratch, 30976 + 16 * n), (sp - 144#64, 144)]
      (trace_of args pc sp ra)

/-- A call permutes one Keccak state, with 256 bytes of stack. -/
def keccak_correct (mc : List (BitVec 8)) : Prop :=
  ∀ (a rc : BitVec 64) (A : List (BitVec 64)) (pc sp ra : BitVec 64),
    separate convention mc pc sp [(rc, 192)]
      [(a, 200), (sp - 256#64, 256)] →
    call_correct convention mc pc sp ra
      [a, rc]
      [(a, 200), (sp - 256#64, 256)]
      (fun m => memory_words a 25 m = A ∧ memory_words rc 24 m = round_constants)
      (fun _ m => memory_words a 25 m = keccak_f A)

def keccak_safe (mc : List (BitVec 8)) : Prop :=
  ∃ trace_of : List (BitVec 64) → BitVec 64 → BitVec 64 → BitVec 64 → List Event,
  ∀ (a rc : BitVec 64)
    (pc sp ra : BitVec 64) (args : List (BitVec 64)),
    separate convention mc pc sp [(rc, 192)]
      [(a, 200), (sp - 256#64, 256)] →
    args =
      [a, rc] →
    call_safe convention mc pc sp ra args
      [(rc, 192), (a, 200), (sp - 256#64, 256)]
      [(a, 200), (sp - 256#64, 256)]
      (trace_of args pc sp ra)

/-- A call permutes two Keccak states, with 832 bytes of stack. -/
def keccak_pair_correct (mc : List (BitVec 8)) : Prop :=
  ∀ (a rc counts : BitVec 64) (A : List (BitVec 64)) (pc sp ra : BitVec 64),
    separate convention mc pc sp [(rc, 192), (counts, 640)]
      [(a, 400), (sp - 832#64, 832)] →
    call_correct convention mc pc sp ra
      [a, rc, counts]
      [(a, 400), (sp - 832#64, 832)]
      (fun m => memory_words a 50 m = A ∧ memory_words rc 24 m = round_constants ∧
        memory_words counts 80 m = keccak_pair_counts)
      (fun _ m => permuted A (memory_words a 50 m))

def keccak_pair_safe (mc : List (BitVec 8)) : Prop :=
  ∃ trace_of : List (BitVec 64) → BitVec 64 → BitVec 64 → BitVec 64 → List Event,
  ∀ (a rc counts : BitVec 64)
    (pc sp ra : BitVec 64) (args : List (BitVec 64)),
    separate convention mc pc sp [(rc, 192), (counts, 640)]
      [(a, 400), (sp - 832#64, 832)] →
    args =
      [a, rc, counts] →
    call_safe convention mc pc sp ra args
      [(rc, 192), (counts, 640), (a, 400), (sp - 832#64, 832)]
      [(a, 400), (sp - 832#64, 832)]
      (trace_of args pc sp ra)

/-- A call permutes one Keccak state in vector registers. The table at `rc` need not be apart from
the state: the routine has loaded it all when it stores. -/
def keccak_vector_correct (mc : List (BitVec 8)) : Prop :=
  ∀ (a rc : BitVec 64) (A : List (BitVec 64)) (pc sp ra : BitVec 64),
    separate convention mc pc sp [] [(a, 200)] →
    call_correct convention mc pc sp ra
      [a, rc]
      [(a, 200)]
      (fun m => memory_words a 25 m = A ∧ memory_words rc 24 m = round_constants)
      (fun z m => high_zero z ∧ memory_words a 25 m = keccak_f A)

def keccak_vector_safe (mc : List (BitVec 8)) : Prop :=
  ∃ trace_of : List (BitVec 64) → BitVec 64 → BitVec 64 → BitVec 64 → List Event,
  ∀ (a rc : BitVec 64)
    (pc sp ra : BitVec 64) (args : List (BitVec 64)),
    separate convention mc pc sp [] [(a, 200)] →
    args =
      [a, rc] →
    call_safe convention mc pc sp ra args
      [(a, 200), (rc, 192)]
      [(a, 200)]
      (trace_of args pc sp ra)

end FrodoAsm.Spec.X86
