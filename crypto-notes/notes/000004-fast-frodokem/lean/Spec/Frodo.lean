import Standards.Fips197
import Spec.Keccak

/-!
# What the FrodoKEM routines compute

The definitions in which the theorems of the FrodoKEM routines of both architectures are stated:
the entries of the matrix `A` from AES-128 and the input of a row from SHAKE128
(draft-longa-cfrg-frodokem-03, sections 6.7.1 and 6.7.2), the products modulo `2 ^ 16`, the table
that the aarch64 products read, the sampler (section 6.5), and the steps of the sponge
of FIPS 202 on a state. AES, Keccak-f[1600] and SHAKE128 are those of note 000014. `Witness/Frodo.lean`, `Witness/FrodoAes.lean` and `Witness/FrodoSample.lean` have
known answers.

A matrix in memory is a list of bytes, two to an entry, the low byte first. The entries of a list
are read with `nth` of `Spec/Basic.lean`, which is zero past the end.

The definitions have the names and the shape of those in which `../code/src/frodo/kernel.rs` states its
contracts, with natural numbers for indices. `Proof/Verus/` proves that the two agree where the
contracts read them.
-/

namespace FrodoAsm.Frodo

open Keccak
open Standards (bitsOfBytesLsb bytesOfBitsLsb)
open Standards.Fips197 (Block State Schedule four toState toBlock ADDROUNDKEY MIXCOLUMNS SHIFTROWS
  SUBBYTES CIPHER)
open Standards.Fips202 (SHAKE128)

/-! ## Words and sums -/

/-- Entry `i` of an array of 16-bit words. -/
def word (m : List (BitVec 8)) (i : Nat) : Int :=
  ((nth (2 * i) m).toNat : Int) + 256 * ((nth (2 * i + 1) m).toNat : Int)

/-- `f 0 + ... + f (n - 1)`. -/
def sum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sum n f + f n

/-- `x 0 * y 0 + ... + x (n - 1) * y (n - 1)`. -/
def dot (n : Nat) (x y : Nat → Int) : Int := sum n fun k => x k * y k

/-- Entries `i` to `j - 1` of a list. -/
def subrange {α : Type} (l : List α) (i j : Nat) : List α := (l.take j).drop i

/-- The dimensions that the routines are proved at. -/
def valid_n (n : Nat) : Prop := n = 640 ∨ n = 976 ∨ n = 1344

/-- The most blocks that the x86-64 products with AES squeeze beside the product. -/
def riding_blocks (n : Nat) : Nat := if n = 640 then 46 else if n = 976 then 116 else 159

/-! ## The matrix from AES-128 (section 6.7.1) -/

/-- The first sixteen bytes of a list. -/
def as_block (b : List (BitVec 8)) : Block := .ofFn fun i => nth i b

/-- The first 176 bytes of a list, as a key schedule of ten rounds. -/
def as_schedule (rk : List (BitVec 8)) : Schedule 10 :=
  .ofFn fun j => .ofFn fun k => nth (4 * j + k) rk

@[irreducible] def cipher (inp rk : List (BitVec 8)) : List (BitVec 8) :=
  (CIPHER (as_block inp) 10 (as_schedule rk)).toList

/-- The block `b = i || j || 0 || 0 || 0 || 0 || 0 || 0`. -/
def aes_input (i j : Nat) : List (BitVec 8) :=
  [BitVec.ofNat 8 (i % 256), BitVec.ofNat 8 (i / 256), BitVec.ofNat 8 (j % 256),
    BitVec.ofNat 8 (j / 256)] ++ List.replicate 12 0

/-- `C[i,j]`, before its reduction modulo `q`, for the key schedule `rk` of `seedA`. -/
def aes_entry (rk : List (BitVec 8)) (i j : Nat) : Int :=
  word (cipher (aes_input i (j - j % 8)) rk) (j % 8)

/-! ## The sponge (FIPS 202, sections 4 to 6)

The standard gives the sponge as one function. The routines do parts of it on a state, which are
defined here. -/

/-- `keccak_f` applied `k` times. -/
def iter_p (s : List (BitVec 64)) : Nat → List (BitVec 64)
  | 0 => s
  | k + 1 => keccak_f (iter_p s k)

/-- The little-endian word at bytes `i` to `i + 7` of `b`. -/
def le64_at (b : List (BitVec 8)) (i : Nat) : BitVec 64 :=
  (nth i b).setWidth 64 ||| (nth (i + 1) b).setWidth 64 <<< 8 |||
    (nth (i + 2) b).setWidth 64 <<< 16 ||| (nth (i + 3) b).setWidth 64 <<< 24 |||
    (nth (i + 4) b).setWidth 64 <<< 32 ||| (nth (i + 5) b).setWidth 64 <<< 40 |||
    (nth (i + 6) b).setWidth 64 <<< 48 ||| (nth (i + 7) b).setWidth 64 <<< 56

/-- The state with a block added to its first lanes (Algorithm 8, step 6). -/
def xor_block (s : List (BitVec 64)) (p : List (BitVec 8)) : List (BitVec 64) :=
  lanes fun l => if 8 * l + 8 ≤ p.length then nth l s ^^^ le64_at p (8 * l) else nth l s

/-- Byte `j` of the state. -/
def state_byte (s : List (BitVec 64)) (j : Nat) : BitVec 8 :=
  ((nth (j / 8) s >>> (8 * (j % 8))) &&& 0xff).setWidth 8

/-- The state after the first `k` blocks of `r` bytes of `p`, each added and then permuted. -/
def absorb_steps (r : Nat) : Nat → List (BitVec 64) → List (BitVec 8) → List (BitVec 64)
  | 0, s, _ => s
  | k + 1, s, p => absorb_steps r k (keccak_f (xor_block s (p.take r))) (p.drop r)

/-- The state after the whole blocks of `p` (Algorithm 8, steps 5 and 6). -/
def absorb_blocks (s : List (BitVec 64)) (p : List (BitVec 8)) (r : Nat) : List (BitVec 64) :=
  absorb_steps r (p.length / r) s p

/-- `outlen` bytes of SHAKE128. -/
@[irreducible] def shake128 (m : List (BitVec 8)) (outlen : Nat) : List (BitVec 8) :=
  (bytesOfBitsLsb (SHAKE128 (bitsOfBytesLsb m) (8 * outlen))).toList

/-- `len` bytes from the state `s`, with a permutation before each block of `rate` bytes. -/
def squeezed (s : List (BitVec 64)) (rate len : Nat) : List (BitVec 8) :=
  (List.range len).map fun t => state_byte (iter_p s (t / rate + 1)) (t % rate)

/-- The state in the first 200 bytes of `b`. -/
def lanes_of (b : List (BitVec 8)) : List (BitVec 64) := lanes fun l => le64_at b (8 * l)

/-- State `u` of an array of states. -/
def group (s : List (BitVec 64)) (u : Nat) : List (BitVec 64) := subrange s (25 * u) (25 * u + 25)

/-- Each state of `after` is the permutation of that state of `before`. -/
def permuted (before after : List (BitVec 64)) : Prop :=
  after.length = before.length ∧
    ∀ u : Nat, u < before.length / 25 → group after u = keccak_f (group before u)

/-! ## The matrix from SHAKE128 (section 6.7.2) -/

/-- The input `i || seedA`. -/
def row_input (seed : List (BitVec 8)) (i : Nat) : List (BitVec 8) :=
  [BitVec.ofNat 8 (i % 256), BitVec.ofNat 8 (i / 256)] ++ seed

/-! ## The products -/

/-- The matrix whose row `r` is the words from byte `r * stride` of `rows`. -/
def stored (rows : List (BitVec 8)) (stride r j : Nat) : Int :=
  ((nth (r * stride + 2 * j) rows).toNat : Int) +
    256 * ((nth (r * stride + 2 * j + 1) rows).toNat : Int)

/-- `out` is `count` rows of `A S` from row `first`, for `S^T` in `st`: `count` rows of 8. -/
def is_as (n : Nat) (a : Nat → Nat → Int) (first count : Nat) (st out : List (BitVec 8)) : Prop :=
  ∀ r k : Nat, r < count → k < 8 → word out (8 * r + k) =
    dot n (fun j => a (first + r) j) (fun j => word st (k * n + j)) % 0x10000

/-- Where entry `[k,j]` of a matrix of 8 rows of `n` is held: row by row, or in tiles of 8
columns. -/
def place (tiled : Bool) (n k j : Nat) : Nat :=
  if tiled then 64 * (j / 8) + 8 * k + j % 8 else k * n + j

/-- `out` is `S A`, for `S` in `s`. -/
def is_sa (tiled : Bool) (n : Nat) (a : Nat → Nat → Int) (s out : List (BitVec 8)) : Prop :=
  ∀ k j : Nat, k < 8 → j < n → word out (place tiled n k j) =
    dot n (fun i => word s (k * n + i)) (fun i => a i j) % 0x10000

/-- `out` is 8 columns of `S A` from column `first`: 8 rows of 8. -/
def is_sa_tile (n : Nat) (a : Nat → Nat → Int) (first : Nat) (s out : List (BitVec 8)) : Prop :=
  ∀ k t : Nat, k < 8 → t < 8 → word out (8 * k + t) =
    dot n (fun i => word s (k * n + i)) (fun i => a i (first + t)) % 0x10000

/-- `after` is `before` plus the product of `count` columns of `S` from column `first` with the
`count` rows of `a`. -/
def adds_rows (tiled : Bool) (n : Nat) (a : Nat → Nat → Int) (first count : Nat)
    (s before after : List (BitVec 8)) : Prop :=
  ∀ k j : Nat, k < 8 → j < n → word after (place tiled n k j) =
    (word before (place tiled n k j) +
      dot count (fun r => word s (k * n + first + r)) (fun r => a r j)) % 0x10000

/-! ## The table of the aarch64 products -/

inductive Layout where
  | Mla
  | Dot

/-- `table` holds the matrix `s` of 8 rows of `n` as the aarch64 products read it. -/
def holds_operand (layout : Layout) (table s : List (BitVec 8)) (n : Nat) : Prop :=
  match layout with
  | .Mla => ∀ k i : Nat, k < 8 → i < n → word table (16 * i + 8 + k) = word s (k * n + i)
  | .Dot =>
    (∀ k i : Nat, k < 8 → i < n →
      ((nth (128 * (i / 4) + 64 + 4 * k + i % 4) table).toNat : Int) = word s (k * n + i) % 256) ∧
    ∀ k : Nat, k < 8 →
      word table (16 * n + 120 + k) = (128 * sum n fun i => word s (k * n + i)) % 0x10000

/-- The state of AES after two rounds on `b`, before the key of the second round is added. -/
@[irreducible] def two_rounds (rk b : List (BitVec 8)) : Block :=
  let round (s : State) := MIXCOLUMNS (SHIFTROWS (SUBBYTES s))
  let w := as_schedule rk
  toBlock (round (ADDROUNDKEY (round (ADDROUNDKEY (toState (as_block b)) (four w 0))) (four w 4)))

/-- What index `i`, as a column or as a row, adds to `two_rounds`. -/
def index_term (rk : List (BitVec 8)) (by_column : Bool) (i : Nat) : List (BitVec 8) :=
  let b := if by_column then aes_input 0 i else aes_input i 0
  (Vector.zipWith (· ^^^ ·) (two_rounds rk b) (two_rounds rk (aes_input 0 0))).toList

/-- The byte of the table at which the term of index `i` starts. -/
def term_at (layout : Layout) (i : Nat) : Nat :=
  match layout with
  | .Mla => 32 * i
  | .Dot => 128 * (i / 4) + 16 * (i % 4)

/-- `table` holds `index_term` of every index below `n`. -/
def holds_terms (layout : Layout) (table rk : List (BitVec 8)) (by_column : Bool) (n : Nat) :
    Prop :=
  ∀ i : Nat, i < n →
    subrange table (term_at layout i) (term_at layout i + 16) = index_term rk by_column i

/-! ## The sampler (section 6.5) -/

/-- The sample of the word `r` under the 12 words of `table`, as a signed integer. -/
def sample_word (table : List (BitVec 8)) (r : Int) : Int :=
  let e := sum 12 fun i => if r / 2 > word table i then 1 else 0
  if r % 2 = 0 then e else -e

/-- Each word of `after` is the sample of that word of `before`. -/
def samples (table before after : List (BitVec 8)) : Prop :=
  after.length = before.length ∧
    ∀ i : Nat, i < before.length / 2 → word after i = sample_word table (word before i) % 0x10000

/-- The word `w`, read as a signed integer, is at most 12 from zero. -/
def small (w : Int) : Prop := w ≤ 12 ∨ 0x10000 - 12 ≤ w

/-- Every word of `m` is small. -/
def all_small (m : List (BitVec 8)) : Prop := ∀ i : Nat, i < m.length / 2 → small (word m i)

end FrodoAsm.Frodo
