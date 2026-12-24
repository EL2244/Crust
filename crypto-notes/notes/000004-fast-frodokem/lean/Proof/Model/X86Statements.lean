import Proof.Model.Memory
import Spec.X86Tables
import Proof.Model.X86Forms

/-! # The statements of `Spec/X86Statements.lean` in the working model -/

namespace FrodoAsm.X86

open Keccak Frodo

/-- The regions `ws` that a call writes are apart from the code, from the slot of the return
address, from each other and from the regions `ro` that it only reads. -/
def separate (pc len : Nat) (sp : BitVec 64) (ro ws : List (BitVec 64 × Nat)) : Prop :=
  apart pc len sp ws ∧ ws.Pairwise no_overlap ∧ ∀ r ∈ ws, ∀ q ∈ ro, no_overlap q r

/-- The vector registers 16 to 31 are zero. -/
def high_zero (z : BitVec 5 → BitVec 512) : Prop := ∀ j : BitVec 5, 16 ≤ j.toNat → z j = 0#512

/-- A call replaces each word by its sample. -/
def sample_correct (mc : List (BitVec 8)) : Prop :=
  ∀ (x table : BitVec 64) (len : Nat) (X T : List (BitVec 8))
    (pc : Nat) (sp ra : BitVec 64),
    0 < len ∧ len % 128 = 0 →
    separate pc mc.length sp [(table, 24)]
      [(x, len)] →
    call_correct mc pc sp ra
      [x, table, BitVec.ofNat 64 len]
      [(x, len)]
      (fun m => load_list x len m = X ∧ load_list table 24 m = T ∧
        ∀ i, i < 12 → word T i ≤ 32767)
      (fun _ m => samples T X (load_list x len m))

def sample_safe (mc : List (BitVec 8)) : Prop :=
  ∃ trace_of : List (BitVec 64) → Nat → BitVec 64 → BitVec 64 → List trace_event,
  ∀ (e : List trace_event) (x table : BitVec 64) (len : Nat)
    (pc : Nat) (sp ra : BitVec 64) (args : List (BitVec 64)),
    0 < len ∧ len % 128 = 0 →
    separate pc mc.length sp [(table, 24)]
      [(x, len)] →
    args =
      [x, table, BitVec.ofNat 64 len] →
    call_safe mc pc sp ra args
      [(table, 24), (x, len)]
      [(x, len)]
      e (trace_of args pc sp ra)

/-- A call writes the product of `count` stored rows with `S`. -/
def rows_as_correct (mc : List (BitVec 8))
    (Left : (BitVec 5 → BitVec 512) → Prop) : Prop :=
  ∀ (out s rows : BitVec 64) (n stride count : Nat) (S A : List (BitVec 8))
    (pc : Nat) (sp ra : BitVec 64),
    valid_n n ∧ (count = 4 ∨ count = 8) ∧ 2 * n ≤ stride ∧ stride ≤ 4096 →
    separate pc mc.length sp [(s, 16 * n), (rows, count * stride)]
      [(out, 16 * count)] →
    call_correct mc pc sp ra
      [out, s, rows, BitVec.ofNat 64 n, BitVec.ofNat 64 stride, BitVec.ofNat 64 count]
      [(out, 16 * count)]
      (fun m => load_list s (16 * n) m = S ∧ load_list rows (count * stride) m = A)
      (fun z m => Left z ∧
        is_as n (stored A stride) 0 count S (load_list out (16 * count) m))

def rows_as_safe (mc : List (BitVec 8)) : Prop :=
  ∃ trace_of : List (BitVec 64) → Nat → BitVec 64 → BitVec 64 → List trace_event,
  ∀ (e : List trace_event) (out s rows : BitVec 64) (n stride count : Nat)
    (pc : Nat) (sp ra : BitVec 64) (args : List (BitVec 64)),
    valid_n n ∧ (count = 4 ∨ count = 8) ∧ 2 * n ≤ stride ∧ stride ≤ 4096 →
    separate pc mc.length sp [(s, 16 * n), (rows, count * stride)]
      [(out, 16 * count)] →
    args =
      [out, s, rows, BitVec.ofNat 64 n, BitVec.ofNat 64 stride, BitVec.ofNat 64 count] →
    call_safe mc pc sp ra args
      [(s, 16 * n), (rows, count * stride)]
      [(out, 16 * count)]
      e (trace_of args pc sp ra)

/-- A variant that takes `count` stored rows adds their product with `count` columns of `S`. -/
def rows_sa_correct (mc : List (BitVec 8)) (count : Nat)
    (Left : (BitVec 5 → BitVec 512) → Prop) : Prop :=
  ∀ (out s rows : BitVec 64) (first n stride : Nat) (S A B : List (BitVec 8))
    (pc : Nat) (sp ra : BitVec 64),
    valid_n n ∧ first + count ≤ n ∧ 2 * n ≤ stride ∧ stride ≤ 4096 →
    separate pc mc.length sp [(s, 16 * n), (rows, count * stride)]
      [(out, 16 * n)] →
    call_correct mc pc sp ra
      [out, s + BitVec.ofNat 64 (2 * first), rows, BitVec.ofNat 64 n, BitVec.ofNat 64 stride]
      [(out, 16 * n)]
      (fun m => load_list s (16 * n) m = S ∧ load_list rows (count * stride) m = A ∧
        load_list out (16 * n) m = B)
      (fun z m => Left z ∧
        adds_rows false n (stored A stride) first count S B
        (load_list out (16 * n) m))

def rows_sa_safe (mc : List (BitVec 8)) (count : Nat) : Prop :=
  ∃ trace_of : List (BitVec 64) → Nat → BitVec 64 → BitVec 64 → List trace_event,
  ∀ (e : List trace_event) (out s rows : BitVec 64) (first n stride : Nat)
    (pc : Nat) (sp ra : BitVec 64) (args : List (BitVec 64)),
    valid_n n ∧ first + count ≤ n ∧ 2 * n ≤ stride ∧ stride ≤ 4096 →
    separate pc mc.length sp [(s, 16 * n), (rows, count * stride)]
      [(out, 16 * n)] →
    args =
      [out, s + BitVec.ofNat 64 (2 * first), rows, BitVec.ofNat 64 n, BitVec.ofNat 64 stride] →
    call_safe mc pc sp ra args
      [(s, 16 * n), (rows, count * stride), (out, 16 * n)]
      [(out, 16 * n)]
      e (trace_of args pc sp ra)

/-- A variant that writes `L` rows and uses `k` bytes of stack leaves in each row the first blocks
of SHAKE128 of the row's input. -/
def shake_rows_correct (mc : List (BitVec 8)) (L k : Nat)
    (Left : (BitVec 5 → BitVec 512) → Prop) : Prop :=
  ∀ (out seed rc : BitVec 64) (first blocks stride : Nat) (D : List (BitVec 8))
    (pc : Nat) (sp ra : BitVec 64),
    1 ≤ blocks ∧ blocks ≤ 16 ∧ 168 * blocks + 8 ≤ stride ∧ stride ≤ 4096 ∧ first + L ≤ 0x10000 →
    separate pc mc.length sp [(seed, 16), (rc, 192)]
      [(out, L * stride), (sp - BitVec.ofNat 64 k, k)] →
    call_correct mc pc sp ra
      [out, seed, rc, BitVec.ofNat 64 first, BitVec.ofNat 64 blocks, BitVec.ofNat 64 stride]
      [(out, L * stride), (sp - BitVec.ofNat 64 k, k)]
      (fun m => load_list seed 16 m = D ∧ memory_words rc 24 m = round_constants)
      (fun z m => Left z ∧
        ∀ r, r < L →
        subrange (load_list out (L * stride) m) (r * stride) (r * stride + 168 * blocks) =
          shake128 (row_input D (first + r)) (168 * blocks))

def shake_rows_safe (mc : List (BitVec 8)) (L k : Nat) : Prop :=
  ∃ trace_of : List (BitVec 64) → Nat → BitVec 64 → BitVec 64 → List trace_event,
  ∀ (e : List trace_event) (out seed rc : BitVec 64) (first blocks stride : Nat)
    (pc : Nat) (sp ra : BitVec 64) (args : List (BitVec 64)),
    1 ≤ blocks ∧ blocks ≤ 16 ∧ 168 * blocks + 8 ≤ stride ∧ stride ≤ 4096 ∧ first + L ≤ 0x10000 →
    separate pc mc.length sp [(seed, 16), (rc, 192)]
      [(out, L * stride), (sp - BitVec.ofNat 64 k, k)] →
    args =
      [out, seed, rc, BitVec.ofNat 64 first, BitVec.ofNat 64 blocks, BitVec.ofNat 64 stride] →
    call_safe mc pc sp ra args
      [(seed, 16), (rc, 192), (out, L * stride), (sp - BitVec.ofNat 64 k, k)]
      [(out, L * stride), (sp - BitVec.ofNat 64 k, k)]
      e (trace_of args pc sp ra)

/-- A call absorbs into the first state if `rin` is not zero, writes the output of the second if
`rout` is not zero, and permutes the second once for each block. -/
def sponge2_correct (mc : List (BitVec 8)) : Prop :=
  ∀ (st table input out : BitVec 64) (blocks rin rout : Nat) (A : List (BitVec 64))
    (P : List (BitVec 8)) (pc : Nat) (sp ra : BitVec 64),
    1 ≤ blocks ∧ blocks ≤ 1024 ∧ (rin = 0 ∨ rin = 136 ∨ rin = 168) ∧
      (rout = 0 ∨ rout = 136 ∨ rout = 168) →
    separate pc mc.length sp [(table, 1088), (input, blocks * rin)]
      [(st, 400), (out, blocks * rout)] →
    call_correct mc pc sp ra
      [st, table, input, out, BitVec.ofNat 64 blocks, BitVec.ofNat 64 (rin + 2 ^ 16 * rout)]
      [(st, 400), (out, blocks * rout)]
      (fun m => memory_words st 50 m = A ∧ load_list input (blocks * rin) m = P ∧
        memory_words table 136 m = sponge2_table)
      (fun z m => high_zero z ∧
        (rin ≠ 0 → group (memory_words st 50 m) 0 = absorb_blocks (group A 0) P rin) ∧
        (rout ≠ 0 →
          load_list out (blocks * rout) m = squeezed (group A 1) rout (blocks * rout)) ∧
        group (memory_words st 50 m) 1 = iter_p (group A 1) blocks)

def sponge2_safe (mc : List (BitVec 8)) : Prop :=
  ∃ trace_of : List (BitVec 64) → Nat → BitVec 64 → BitVec 64 → List trace_event,
  ∀ (e : List trace_event) (st table input out : BitVec 64) (blocks rin rout : Nat)
    (pc : Nat) (sp ra : BitVec 64) (args : List (BitVec 64)),
    1 ≤ blocks ∧ blocks ≤ 1024 ∧ (rin = 0 ∨ rin = 136 ∨ rin = 168) ∧
      (rout = 0 ∨ rout = 136 ∨ rout = 168) →
    separate pc mc.length sp [(table, 1088), (input, blocks * rin)]
      [(st, 400), (out, blocks * rout)] →
    args =
      [st, table, input, out, BitVec.ofNat 64 blocks, BitVec.ofNat 64 (rin + 2 ^ 16 * rout)] →
    call_safe mc pc sp ra args
      [(table, 1088), (input, blocks * rin), (st, 400)]
      [(st, 400), (out, blocks * rout)]
      e (trace_of args pc sp ra)

/-- `aes_as` and `aes_sa`, where `product` is `aes_as_product` or `aes_sa_product`. Beside the
product a call squeezes `blocks` blocks from the state at the start of `scratch`. -/
def aes_correct (mc : List (BitVec 8))
    (product : Nat → List (BitVec 8) → List (BitVec 8) → List (BitVec 8) → Prop)
    (Left : (BitVec 5 → BitVec 512) → Prop) : Prop :=
  ∀ (out s rk xout scratch : BitVec 64) (n blocks rate : Nat) (S K T : List (BitVec 8))
    (pc : Nat) (sp ra : BitVec 64),
    valid_n n ∧ (rate = 136 ∨ rate = 168) ∧ blocks ≤ riding_blocks n →
    separate pc mc.length sp [(s, 16 * n), (rk, 176)]
      [(out, 16 * n), (xout, blocks * rate), (scratch, 30976 + 16 * n), (sp - 144#64, 144)] →
    call_correct mc pc sp ra
      [out, s, rk, xout, scratch, BitVec.ofNat 64 (n + 2 ^ 16 * blocks + 2 ^ 32 * rate)]
      [(out, 16 * n), (xout, blocks * rate), (scratch, 30976 + 16 * n), (sp - 144#64, 144)]
      (fun m => load_list s (16 * n) m = S ∧ load_list rk 176 m = K ∧
        load_list scratch (30976 + 16 * n) m = T)
      (fun z m => Left z ∧
        product n K S (load_list out (16 * n) m) ∧
        load_list xout (blocks * rate) m = squeezed (lanes_of T) rate (blocks * rate))

def aes_safe (mc : List (BitVec 8)) : Prop :=
  ∃ trace_of : List (BitVec 64) → Nat → BitVec 64 → BitVec 64 → List trace_event,
  ∀ (e : List trace_event) (out s rk xout scratch : BitVec 64) (n blocks rate : Nat)
    (pc : Nat) (sp ra : BitVec 64) (args : List (BitVec 64)),
    valid_n n ∧ (rate = 136 ∨ rate = 168) ∧ blocks ≤ riding_blocks n →
    separate pc mc.length sp [(s, 16 * n), (rk, 176)]
      [(out, 16 * n), (xout, blocks * rate), (scratch, 30976 + 16 * n), (sp - 144#64, 144)] →
    args =
      [out, s, rk, xout, scratch, BitVec.ofNat 64 (n + 2 ^ 16 * blocks + 2 ^ 32 * rate)] →
    call_safe mc pc sp ra args
      [(s, 16 * n), (rk, 176),
        (out, 16 * n), (scratch, 30976 + 16 * n), (sp - 144#64, 144)]
      [(out, 16 * n), (xout, blocks * rate), (scratch, 30976 + 16 * n), (sp - 144#64, 144)]
      e (trace_of args pc sp ra)

/-- A call permutes one Keccak state, with 256 bytes of stack. -/
def keccak_correct (mc : List (BitVec 8)) : Prop :=
  ∀ (a rc : BitVec 64) (A : List (BitVec 64)) (pc : Nat) (sp ra : BitVec 64),
    separate pc mc.length sp [(rc, 192)]
      [(a, 200), (sp - 256#64, 256)] →
    call_correct mc pc sp ra
      [a, rc]
      [(a, 200), (sp - 256#64, 256)]
      (fun m => memory_words a 25 m = A ∧ memory_words rc 24 m = round_constants)
      (fun _ m => memory_words a 25 m = keccak_f A)

def keccak_safe (mc : List (BitVec 8)) : Prop :=
  ∃ trace_of : List (BitVec 64) → Nat → BitVec 64 → BitVec 64 → List trace_event,
  ∀ (e : List trace_event) (a rc : BitVec 64)
    (pc : Nat) (sp ra : BitVec 64) (args : List (BitVec 64)),
    separate pc mc.length sp [(rc, 192)]
      [(a, 200), (sp - 256#64, 256)] →
    args =
      [a, rc] →
    call_safe mc pc sp ra args
      [(rc, 192), (a, 200), (sp - 256#64, 256)]
      [(a, 200), (sp - 256#64, 256)]
      e (trace_of args pc sp ra)

/-- A call permutes two Keccak states, with 832 bytes of stack. -/
def keccak_pair_correct (mc : List (BitVec 8)) : Prop :=
  ∀ (a rc counts : BitVec 64) (A : List (BitVec 64)) (pc : Nat) (sp ra : BitVec 64),
    separate pc mc.length sp [(rc, 192), (counts, 640)]
      [(a, 400), (sp - 832#64, 832)] →
    call_correct mc pc sp ra
      [a, rc, counts]
      [(a, 400), (sp - 832#64, 832)]
      (fun m => memory_words a 50 m = A ∧ memory_words rc 24 m = round_constants ∧
        memory_words counts 80 m = keccak_pair_counts)
      (fun _ m => permuted A (memory_words a 50 m))

def keccak_pair_safe (mc : List (BitVec 8)) : Prop :=
  ∃ trace_of : List (BitVec 64) → Nat → BitVec 64 → BitVec 64 → List trace_event,
  ∀ (e : List trace_event) (a rc counts : BitVec 64)
    (pc : Nat) (sp ra : BitVec 64) (args : List (BitVec 64)),
    separate pc mc.length sp [(rc, 192), (counts, 640)]
      [(a, 400), (sp - 832#64, 832)] →
    args =
      [a, rc, counts] →
    call_safe mc pc sp ra args
      [(rc, 192), (counts, 640), (a, 400), (sp - 832#64, 832)]
      [(a, 400), (sp - 832#64, 832)]
      e (trace_of args pc sp ra)

end FrodoAsm.X86
