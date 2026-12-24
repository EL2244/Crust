import Spec.Call
import Spec.Frodo

/-!
# The statements of the aarch64 routines

As `Spec/X86Statements.lean`: a statement of correctness and one of safety for the code `mc` of each
function. In the second the events of a call are a function of the addresses and counts that it
names, of the address of the code and the return address, and of the stack pointer where the
routine has a frame. `layout` is the form of the table that a product reads.
-/

namespace FrodoAsm.Spec.Arm

open Keccak Frodo FrodoAsm.Arm Isa.Core

/-- The products with `SDOT` need every entry of the matrix to be at most 12 from zero. -/
def suits (layout : Layout) (g : List (BitVec 8)) (n : Nat) : Prop :=
  match layout with
  | .Mla => True
  | .Dot => g.length = 16 * n ∧ all_small g

variable (mc : List (BitVec 8))

/-- A call replaces each word by its sample. -/
def sample_correct : Prop :=
  ∀ (x table : BitVec 64) (len : Nat) (X T : List (BitVec 8)) (pc sp ra : BitVec 64),
    0 < len ∧ len % 128 = 0 →
    separate convention mc pc sp [(table, 24)] [(x, len)] →
    call_correct convention mc pc sp ra
      [x, BitVec.ofNat 64 len, table]
      [(x, len)]
      (fun m => m.bytes x len = X ∧ m.bytes table 24 = T ∧
        ∀ i, i < 12 → word T i ≤ 32767)
      (fun _ m => samples T X (m.bytes x len))

def sample_safe : Prop :=
  ∃ trace_of : BitVec 64 → BitVec 64 → Nat → BitVec 64 → BitVec 64 → List Event,
  ∀ (x table : BitVec 64) (len : Nat) (pc sp ra : BitVec 64),
    0 < len ∧ len % 128 = 0 →
    separate convention mc pc sp [(table, 24)] [(x, len)] →
    call_safe convention mc pc sp ra
      [x, BitVec.ofNat 64 len, table]
      [(x, len), (table, 24)]
      [(x, len)]
      (trace_of x table len pc ra)

/-- If every entry of `S` is at most 12 from zero, a call leaves in the table the operand `S` and the
terms of the row or column indices for the round keys `K`. -/
def prep_correct (layout : Layout) : Prop :=
  ∀ (table s rk : BitVec 64) (n : Nat) (by_column : Bool) (S K : List (BitVec 8))
    (pc sp ra : BitVec 64),
    valid_n n →
    separate convention mc pc sp [(s, 16 * n), (rk, 176)] [(table, 32 * n + 256)] →
    call_correct convention mc pc sp ra
      [table, s, rk, BitVec.ofNat 64 n, if by_column then 65536#64 else 1#64]
      [(table, 32 * n + 256)]
      (fun m => m.bytes s (16 * n) = S ∧ m.bytes rk 176 = K ∧ all_small S)
      (fun _ m => holds_operand layout (m.bytes table (32 * n + 256)) S n ∧
        holds_terms layout (m.bytes table (32 * n + 256)) K by_column n)

def prep_safe : Prop :=
  ∃ trace_of : BitVec 64 → BitVec 64 → BitVec 64 → Nat → BitVec 64 → BitVec 64 → List Event,
  ∀ (table s rk step : BitVec 64) (n : Nat) (pc sp ra : BitVec 64),
    valid_n n →
    separate convention mc pc sp [(s, 16 * n), (rk, 176)] [(table, 32 * n + 256)] →
    call_safe convention mc pc sp ra
      [table, s, rk, BitVec.ofNat 64 n, step]
      [(table, 32 * n + 256), (s, 16 * n), (rk, 176)]
      [(table, 32 * n + 256)]
      (trace_of table s rk n pc ra)

/-- What a product with `A` from AES reads: the table holds the matrix `g` and the terms for the
round keys, beside `p` Keccak states and the round constants. -/
def tile_pre (layout : Layout) (by_row : Bool) (tab rk st rc : BitVec 64) (n p : Nat)
    (g keys : List (BitVec 8)) (states : List (BitVec 64)) (m : Memory) : Prop :=
  m.bytes rk 176 = keys ∧ memory_words st (25 * p) m = states ∧
    memory_words rc 24 m = round_constants ∧ suits layout g n ∧
    holds_operand layout (m.bytes tab (32 * n + 256)) g n ∧
    holds_terms layout (m.bytes tab (32 * n + 256)) keys by_row n

/-- The output is `count` rows from row `first` of the product for the matrix `g` that the table
holds, and each state is permuted. -/
def as_tile_correct (layout : Layout) (count : Nat) : Prop :=
  ∀ (out tab rk st rc : BitVec 64) (n first p : Nat) (g keys : List (BitVec 8))
    (states : List (BitVec 64)) (pc sp ra : BitVec 64),
    valid_n n ∧ 4 * p ≤ count ∧ first + count ≤ n →
    separate convention mc pc sp [(tab, 32 * n + 256), (rk, 176), (rc, 192)]
      [(out, 16 * count), (st, 200 * p), (sp - 464#64, 464)] →
    call_correct convention mc pc sp ra
      [out, tab, rk, BitVec.ofNat 64 n, BitVec.ofNat 64 first, st, BitVec.ofNat 64 p, rc]
      [(out, 16 * count), (st, 200 * p), (sp - 464#64, 464)]
      (tile_pre layout true tab rk st rc n p g keys states)
      (fun _ m => is_as n (aes_entry keys) first count g (m.bytes out (16 * count)) ∧
        permuted states (memory_words st (25 * p) m))

def as_tile_safe (count : Nat) : Prop :=
  ∃ trace_of : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Nat → Nat → Nat →
    BitVec 64 → BitVec 64 → BitVec 64 → List Event,
  ∀ (out tab rk st rc : BitVec 64) (n first p : Nat) (pc sp ra : BitVec 64),
    valid_n n ∧ 4 * p ≤ count ∧ first + count ≤ n →
    separate convention mc pc sp [(tab, 32 * n + 256), (rk, 176), (rc, 192)]
      [(out, 16 * count), (st, 200 * p), (sp - 464#64, 464)] →
    call_safe convention mc pc sp ra
      [out, tab, rk, BitVec.ofNat 64 n, BitVec.ofNat 64 first, st, BitVec.ofNat 64 p, rc]
      [(tab, 32 * n + 256), (rk, 176), (rc, 192), (out, 16 * count), (st, 200 * p),
        (sp - 464#64, 464)]
      [(out, 16 * count), (st, 200 * p), (sp - 464#64, 464)]
      (trace_of out tab rk st rc n first p pc sp ra)

/-- The regions that `sa_tile` only reads. -/
def sa_tile_reads (layout : Layout) (tab rk rc : BitVec 64) (n : Nat) : List (BitVec 64 × Nat) :=
  match layout with
  | .Mla => [(tab, 32 * n + 256), (rk, 176), (rc, 192)]
  | .Dot => [(rk, 176), (rc, 192)]

/-- The regions that it writes: the variant with `SDOT` writes in the table. -/
def sa_tile_writes (layout : Layout) (out tab st sp : BitVec 64) (n p : Nat) :
    List (BitVec 64 × Nat) :=
  match layout with
  | .Mla => [(out, 128), (st, 200 * p), (sp - 464#64, 464)]
  | .Dot => [(out, 128), (tab, 32 * n + 256), (st, 200 * p), (sp - 464#64, 464)]

/-- The output is columns `first` to `first + 7` of the product for the matrix `g` that the table
holds, the table still holds `g`, and each state is permuted. -/
def sa_tile_correct (layout : Layout) : Prop :=
  ∀ (out tab rk st rc : BitVec 64) (n first p : Nat) (g keys : List (BitVec 8))
    (states : List (BitVec 64)) (pc sp ra : BitVec 64),
    let ro := sa_tile_reads layout tab rk rc n
    let ws := sa_tile_writes layout out tab st sp n p
    valid_n n ∧ p ≤ 2 ∧ first % 8 = 0 ∧ first < n →
    separate convention mc pc sp ro ws →
    call_correct convention mc pc sp ra
      [out, tab, rk, BitVec.ofNat 64 n, BitVec.ofNat 64 first, st, BitVec.ofNat 64 p, rc]
      ws
      (tile_pre layout false tab rk st rc n p g keys states)
      (fun _ m => holds_operand layout (m.bytes tab (32 * n + 256)) g n ∧
        holds_terms layout (m.bytes tab (32 * n + 256)) keys false n ∧
        is_sa_tile n (aes_entry keys) first g (m.bytes out 128) ∧
        permuted states (memory_words st (25 * p) m))

def sa_tile_safe (layout : Layout) : Prop :=
  ∃ trace_of : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Nat → Nat → Nat →
    BitVec 64 → BitVec 64 → BitVec 64 → List Event,
  ∀ (out tab rk st rc : BitVec 64) (n first p : Nat) (pc sp ra : BitVec 64),
    let ro := sa_tile_reads layout tab rk rc n
    let ws := sa_tile_writes layout out tab st sp n p
    valid_n n ∧ p ≤ 2 ∧ first % 8 = 0 ∧ first < n →
    separate convention mc pc sp ro ws →
    call_safe convention mc pc sp ra
      [out, tab, rk, BitVec.ofNat 64 n, BitVec.ofNat 64 first, st, BitVec.ofNat 64 p, rc]
      (ro ++ ws) ws
      (trace_of out tab rk st rc n first p pc sp ra)

/-- The frame of `k` bytes below the stack pointer, if there is one. -/
def frame (sp : BitVec 64) (k : Nat) : List (BitVec 64 × Nat) :=
  if k = 0 then [] else [(sp - BitVec.ofNat 64 k, k)]

/-- The output is the product of four stored rows with the matrix `S` that the table holds. -/
def rows_as_correct (layout : Layout) (k : Nat) : Prop :=
  ∀ (out rows table : BitVec 64) (stride n : Nat) (A S : List (BitVec 8)) (pc sp ra : BitVec 64),
    valid_n n ∧ 2 * n ≤ stride ∧ stride ≤ 4096 →
    separate convention mc pc sp [(rows, 4 * stride), (table, 32 * n + 256)]
      ((out, 64) :: frame sp k) →
    call_correct convention mc pc sp ra
      [out, rows, BitVec.ofNat 64 stride, table, BitVec.ofNat 64 n]
      ((out, 64) :: frame sp k)
      (fun m => m.bytes rows (4 * stride) = A ∧ suits layout S n ∧
        holds_operand layout (m.bytes table (32 * n + 256)) S n)
      (fun _ m => is_as n (stored A stride) 0 4 S (m.bytes out 64))

def rows_as_safe (k : Nat) : Prop :=
  ∃ trace_of : BitVec 64 → BitVec 64 → BitVec 64 → Nat → Nat → BitVec 64 →
    List (BitVec 64 × Nat) → BitVec 64 → List Event,
  ∀ (out rows table : BitVec 64) (stride n : Nat) (pc sp ra : BitVec 64),
    valid_n n ∧ 2 * n ≤ stride ∧ stride ≤ 4096 →
    separate convention mc pc sp [(rows, 4 * stride), (table, 32 * n + 256)]
      ((out, 64) :: frame sp k) →
    call_safe convention mc pc sp ra
      [out, rows, BitVec.ofNat 64 stride, table, BitVec.ofNat 64 n]
      ((rows, 4 * stride) :: (table, 32 * n + 256) :: (out, 64) :: frame sp k)
      ((out, 64) :: frame sp k)
      (trace_of out rows table stride n pc (frame sp k) ra)

/-- The counts of a call of `rows_sa`. -/
def rows_sa_counts (stride first n count : Nat) : Prop :=
  valid_n n ∧ first % 4 = 0 ∧ count % 4 = 0 ∧ 4 ≤ count ∧ count ≤ 24 ∧ first + count ≤ n ∧
    2 * n ≤ stride ∧ stride ≤ 4096

/-- A call adds to the tiles at `out` the product of `count` columns of the matrix `S` that the table
holds, from column `first`, with the `count` stored rows. -/
def rows_sa_correct (layout : Layout) : Prop :=
  ∀ (out rows table : BitVec 64) (stride first n count : Nat) (B A S : List (BitVec 8))
    (pc sp ra : BitVec 64),
    rows_sa_counts stride first n count →
    separate convention mc pc sp [(rows, count * stride), (table, 32 * n + 256)] [(out, 16 * n)] →
    call_correct convention mc pc sp ra
      [out, rows, BitVec.ofNat 64 stride, table + BitVec.ofNat 64 (32 * first), BitVec.ofNat 64 n,
        BitVec.ofNat 64 count]
      [(out, 16 * n)]
      (fun m => m.bytes out (16 * n) = B ∧ m.bytes rows (count * stride) = A ∧
        suits layout S n ∧ holds_operand layout (m.bytes table (32 * n + 256)) S n)
      (fun _ m => adds_rows true n (stored A stride) first count S B
        (m.bytes out (16 * n)))

def rows_sa_safe : Prop :=
  ∃ trace_of : BitVec 64 → BitVec 64 → BitVec 64 → Nat → Nat → Nat → Nat → BitVec 64 → BitVec 64 →
    List Event,
  ∀ (out rows table : BitVec 64) (stride first n count : Nat) (pc sp ra : BitVec 64),
    rows_sa_counts stride first n count →
    separate convention mc pc sp [(rows, count * stride), (table, 32 * n + 256)] [(out, 16 * n)] →
    call_safe convention mc pc sp ra
      [out, rows, BitVec.ofNat 64 stride, table + BitVec.ofNat 64 (32 * first), BitVec.ofNat 64 n,
        BitVec.ofNat 64 count]
      [(out, 16 * n), (rows, count * stride), (table, 32 * n + 256)]
      [(out, 16 * n)]
      (trace_of out rows table stride first n count pc ra)

/-- A variant for `L` rows, with `k` bytes of stack, writes at the start of each row `blocks` blocks
of 168 bytes squeezed from the state of that row. -/
def squeeze_correct (L k : Nat) : Prop :=
  ∀ (out states rc : BitVec 64) (stride blocks : Nat) (A : List (BitVec 64)) (pc sp ra : BitVec 64),
    1 ≤ blocks ∧ 168 * blocks ≤ stride ∧ stride ≤ 4096 →
    separate convention mc pc sp [(states, 200 * L), (rc, 192)]
      [(out, L * stride), (sp - BitVec.ofNat 64 k, k)] →
    call_correct convention mc pc sp ra
      [out, BitVec.ofNat 64 stride, states, BitVec.ofNat 64 blocks, rc]
      [(out, L * stride), (sp - BitVec.ofNat 64 k, k)]
      (fun m => memory_words states (25 * L) m = A ∧ memory_words rc 24 m = round_constants)
      (fun _ m => ∀ r, r < L →
        subrange (m.bytes out (L * stride)) (r * stride) (r * stride + 168 * blocks) =
          squeezed (group A r) 168 (168 * blocks))

def squeeze_safe (L k : Nat) : Prop :=
  ∃ trace_of : BitVec 64 → BitVec 64 → BitVec 64 → Nat → Nat → BitVec 64 → BitVec 64 → BitVec 64 →
    List Event,
  ∀ (out states rc : BitVec 64) (stride blocks : Nat) (pc sp ra : BitVec 64),
    1 ≤ blocks ∧ 168 * blocks ≤ stride ∧ stride ≤ 4096 →
    separate convention mc pc sp [(states, 200 * L), (rc, 192)]
      [(out, L * stride), (sp - BitVec.ofNat 64 k, k)] →
    call_safe convention mc pc sp ra
      [out, BitVec.ofNat 64 stride, states, BitVec.ofNat 64 blocks, rc]
      [(states, 200 * L), (rc, 192), (out, L * stride), (sp - BitVec.ofNat 64 k, k)]
      [(out, L * stride), (sp - BitVec.ofNat 64 k, k)]
      (trace_of out states rc stride blocks pc sp ra)

/-- A call permutes one Keccak state, with `k` bytes of stack. -/
def keccak_correct (k : Nat) : Prop :=
  ∀ (a rc : BitVec 64) (A : List (BitVec 64)) (pc sp ra : BitVec 64),
    separate convention mc pc sp [(rc, 192)] [(a, 200), (sp - BitVec.ofNat 64 k, k)] →
    call_correct convention mc pc sp ra
      [a, rc]
      [(a, 200), (sp - BitVec.ofNat 64 k, k)]
      (fun m => memory_words a 25 m = A ∧ memory_words rc 24 m = round_constants)
      (fun _ m => memory_words a 25 m = keccak_f A)

def keccak_safe (k : Nat) : Prop :=
  ∃ trace_of : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → List Event,
  ∀ (a rc : BitVec 64) (pc sp ra : BitVec 64),
    separate convention mc pc sp [(rc, 192)] [(a, 200), (sp - BitVec.ofNat 64 k, k)] →
    call_safe convention mc pc sp ra
      [a, rc]
      [(rc, 192), (a, 200), (sp - BitVec.ofNat 64 k, k)]
      [(a, 200), (sp - BitVec.ofNat 64 k, k)]
      (trace_of a rc pc sp ra)

end FrodoAsm.Spec.Arm
