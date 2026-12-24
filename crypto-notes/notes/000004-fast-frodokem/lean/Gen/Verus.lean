import Spec.Verus

/-! Written by tools/verus_to_lean.py from Verus's log of ../code. -/

set_option linter.unusedVariables false

namespace FrodoAsm.Verus

variable [Unspecified]

def word (m : Seq u8) (i : Int) : Int :=
  ((Seq.index m (2 * i)).toNat : Int) + 256 * ((Seq.index m (2 * i + 1)).toNat : Int)

def sum (n : Nat) (f : Int → Int) : Int :=
  if n = 0 then 0 else sum (asNat ((n : Int) - 1)) f + f ((n : Int) - 1)
termination_by n
decreasing_by decreases

def sample_word (table : Seq u8) (r : Int) : Int :=
  let e : Int := sum 12 (fun (i : Int) => if r / 2 > word table i then 1 else 0)
  if r % 2 = 0 then e else 0 - e

def samples (table before after : Seq u8) : Prop :=
  Seq.len after = Seq.len before ∧ (∀ (i : Int), 0 ≤ i ∧ i < ((Seq.len before / 2 : Nat) : Int) →
      word after i = sample_word table (word before i) % 65536)

inductive AesForm where
  | Vnni
  | Wino
  | VnniYmm
  | Vaes
  | Aesni
  deriving DecidableEq

abbrev valid_n (n : Nat) : Prop :=
  n = 640 ∨ n = 976 ∨ n = 1344

def riding_blocks (n : Nat) : Nat :=
  if n = 640 then 46 else if n = 976 then 116 else 159

def aes_input (i j : Int) : Seq u8 :=
  Seq.add [asU 8 (i % 256), asU 8 (i / 256), asU 8 (j % 256), asU 8 (j / 256)] (Seq.new 12 (fun
      (_t : Int) => 0#8))

def round_key (w : Seq u8) (round : Nat) : Seq u8 :=
  Seq.subrange w (16 * (round : Int)) (16 * (round : Int) + 16)

def add_round_key (s k : Seq u8) : Seq u8 :=
  Seq.new 16 (fun (i : Int) => Seq.index s i ^^^ Seq.index k i)

def xtimes (b : u8) : u8 :=
  b <<< 1 ^^^ (if b &&& 0x80#8 = 0#8 then 0#8 else 0x1b#8)

def term (c i p : u8) : u8 :=
  if c >>> i.toNat &&& 1#8 = 1#8 then p else 0#8

def sum8 (x0 x1 x2 x3 x4 x5 x6 x7 c : u8) : u8 :=
  term c 0#8 x0 ^^^ (term c 1#8 x1 ^^^ (term c 2#8 x2 ^^^ (term c 3#8 x3 ^^^ (term c 4#8 x4 ^^^
      (term c 5#8 x5 ^^^ (term c 6#8 x6 ^^^ term c 7#8 x7))))))

def product (b c : u8) : u8 :=
  let x1 : u8 := xtimes b
  let x2 : u8 := xtimes x1
  let x3 : u8 := xtimes x2
  let x4 : u8 := xtimes x3
  let x5 : u8 := xtimes x4
  let x6 : u8 := xtimes x5
  let x7 : u8 := xtimes x6
  sum8 b x1 x2 x3 x4 x5 x6 x7 c

def gf_mul (b c : u8) : u8 :=
  product b c

abbrev is_inverse (b c : u8) : Prop :=
  gf_mul b c = 1#8

def gf_inv (b : u8) : u8 :=
  if b = 0#8 then 0#8 else choose fun (c : u8) => is_inverse b c

def bit (b i : u8) : u8 :=
  b >>> i.toNat &&& 1#8

def affine_bit (b i i4 i5 i6 i7 : u8) : u8 :=
  bit b i ^^^ bit b i4 ^^^ bit b i5 ^^^ bit b i6 ^^^ bit b i7 ^^^ bit 0x63#8 i

def affine (b : u8) : u8 :=
  affine_bit b 0#8 4#8 5#8 6#8 7#8 ||| affine_bit b 1#8 5#8 6#8 7#8 0#8 <<< 1 ||| affine_bit b 2#8
      6#8 7#8 0#8 1#8 <<< 2 ||| affine_bit b 3#8 7#8 0#8 1#8 2#8 <<< 3 ||| affine_bit b 4#8 0#8 1#8
      2#8 3#8 <<< 4 ||| affine_bit b 5#8 1#8 2#8 3#8 4#8 <<< 5 ||| affine_bit b 6#8 2#8 3#8 4#8 5#8
      <<< 6 ||| affine_bit b 7#8 3#8 4#8 5#8 6#8 <<< 7

def sbox (b : u8) : u8 :=
  affine (gf_inv b)

def sub_bytes (s : Seq u8) : Seq u8 :=
  Seq.new 16 (fun (i : Int) => sbox (Seq.index s i))

def shift_rows (s : Seq u8) : Seq u8 :=
  Seq.new 16 (fun (i : Int) =>
    let r : Int := i % 4
    let c : Int := i / 4
    Seq.index s (r + 4 * ((c + r) % 4)))

def mix_column (r : Int) (s0 s1 s2 s3 : u8) : u8 :=
  if r = 0 then gf_mul 2#8 s0 ^^^ gf_mul 3#8 s1 ^^^ s2 ^^^ s3 else if r = 1 then s0 ^^^ gf_mul 2#8
      s1 ^^^ gf_mul 3#8 s2 ^^^ s3 else if r = 2 then s0 ^^^ s1 ^^^ gf_mul 2#8 s2 ^^^ gf_mul 3#8 s3
      else gf_mul 3#8 s0 ^^^ s1 ^^^ s2 ^^^ gf_mul 2#8 s3

def mix_columns (s : Seq u8) : Seq u8 :=
  Seq.new 16 (fun (i : Int) =>
    let c : Int := i / 4
    mix_column (i % 4) (Seq.index s (4 * c)) (Seq.index s (4 * c + 1)) (Seq.index s (4 * c + 2))
        (Seq.index s (4 * c + 3)))

def rounds (input w : Seq u8) (round : Nat) : Seq u8 :=
  if round = 0 then add_round_key input (round_key w 0) else add_round_key (mix_columns (shift_rows
      (sub_bytes (rounds input w (asNat ((round : Int) - 1)))))) (round_key w round)
termination_by round
decreasing_by decreases

def cipher (input : Seq u8) (nr : Nat) (w : Seq u8) : Seq u8 :=
  add_round_key (shift_rows (sub_bytes (rounds input w (asNat ((nr : Int) - 1))))) (round_key w nr)

def aes_entry (rk : Seq u8) (i j : Int) : Int :=
  word (cipher (aes_input i (j - j % 8)) 10 rk) (j % 8)

def aes_matrix (rk : Seq u8) : Int → Int → Int :=
  fun (i j : Int) => aes_entry rk i j

def dot (n : Nat) (x y : Int → Int) : Int :=
  sum n (fun (k : Int) => x k * y k)

def is_as (n : Nat) (a : Int → Int → Int) (first : Int) (count : Nat) (st out : Seq u8) : Prop :=
  ∀ (r k : Int), 0 ≤ r ∧ r < (count : Int) ∧ 0 ≤ k ∧ k < 8 → word out (8 * r + k) = dot n (fun
      (j : Int) => a (first + r) j) (fun (j : Int) => word st (k * (n : Int) + j)) % 65536

def le64_at (b : Seq u8) (i : Int) : u64 :=
  asU 64 ((Seq.index b i).toNat : Int) ||| asU 64 ((Seq.index b (i + 1)).toNat : Int) <<< 8 ||| asU
      64 ((Seq.index b (i + 2)).toNat : Int) <<< 16 ||| asU 64 ((Seq.index b (i + 3)).toNat : Int)
      <<< 24 ||| asU 64 ((Seq.index b (i + 4)).toNat : Int) <<< 32 ||| asU 64 ((Seq.index b
      (i + 5)).toNat : Int) <<< 40 ||| asU 64 ((Seq.index b (i + 6)).toNat : Int) <<< 48 ||| asU 64
      ((Seq.index b (i + 7)).toNat : Int) <<< 56

def lanes (b : Seq u8) : Seq u64 :=
  Seq.new 25 (fun (l : Int) => le64_at b (8 * l))

abbrev LANES : usize :=
  25#64

def lane (s : Seq u64) (x y : Int) : u64 :=
  Seq.index s (x + 5 * y)

def theta_c (s : Seq u64) (x : Int) : u64 :=
  lane s x 0 ^^^ lane s x 1 ^^^ lane s x 2 ^^^ lane s x 3 ^^^ lane s x 4

def rotl64 (v : u64) (n : Nat) : u64 :=
  if n = 0 then v else v <<< (asU 64 (n : Int)).toNat ||| v >>> (asU 64 (64 - (n : Int))).toNat

def theta_d (s : Seq u64) (x : Int) : u64 :=
  theta_c s ((x + 4) % 5) ^^^ rotl64 (theta_c s ((x + 1) % 5)) 1

def theta (s : Seq u64) : Seq u64 :=
  Seq.new LANES.toNat (fun (i : Int) => Seq.index s i ^^^ theta_d s (i % 5))

def rho_lane (t : Nat) : Int :=
  if t = 0 then 1 else
  let i : Int := rho_lane (asNat ((t : Int) - 1))
  let x : Int := i % 5
  let y : Int := i / 5
  y + 5 * ((2 * x + 3 * y) % 5)
termination_by t
decreasing_by decreases

def rho_offset_within (i : Int) (n : Nat) : Nat :=
  if n = 0 then 0 else
  let t : Nat := asNat ((n : Int) - 1)
  if rho_lane t = i then (t + 1) * (t + 2) / 2 % 64 else rho_offset_within i t
termination_by n
decreasing_by decreases

def rho_offset (i : Int) : Nat :=
  rho_offset_within i 24

def rho (s : Seq u64) : Seq u64 :=
  Seq.new LANES.toNat (fun (i : Int) => rotl64 (Seq.index s i) (rho_offset i))

def pi_source (i : Int) : Int :=
  (i % 5 + 3 * (i / 5)) % 5 + 5 * (i % 5)

def pi (s : Seq u64) : Seq u64 :=
  Seq.new LANES.toNat (fun (i : Int) => Seq.index s (pi_source i))

def chi (s : Seq u64) : Seq u64 :=
  Seq.new LANES.toNat (fun (i : Int) => Seq.index s i ^^^ ~~~(lane s ((i % 5 + 1) % 5) (i / 5)) &&&
      lane s ((i % 5 + 2) % 5) (i / 5))

def rc_register (n : Nat) : u8 :=
  if n = 0 then 1#8 else
  let r : u8 := rc_register (asNat ((n : Int) - 1))
  r <<< 1 ^^^ (if r >>> 7 &&& 1#8 = 1#8 then 0x71#8 else 0#8)
termination_by n
decreasing_by decreases

abbrev rc (t : Int) : Prop :=
  rc_register (asNat (t % 255)) &&& 1#8 = 1#8

def rc_bit (t : Int) (z : u64) : u64 :=
  if rc t then 1#64 <<< z.toNat else 0#64

def round_constant (ir : Int) : u64 :=
  rc_bit (7 * ir) 0#64 ||| rc_bit (7 * ir + 1) 1#64 ||| rc_bit (7 * ir + 2) 3#64 ||| rc_bit
      (7 * ir + 3) 7#64 ||| rc_bit (7 * ir + 4) 0xf#64 ||| rc_bit (7 * ir + 5) 0x1f#64 ||| rc_bit
      (7 * ir + 6) 0x3f#64

def iota (s : Seq u64) (ir : Int) : Seq u64 :=
  Seq.update s 0 (Seq.index s 0 ^^^ round_constant ir)

def keccak_round (s : Seq u64) (ir : Int) : Seq u64 :=
  iota (chi (pi (rho (theta s)))) ir

def keccak_rounds (s : Seq u64) (n : Nat) : Seq u64 :=
  if n = 0 then s else keccak_round (keccak_rounds s (asNat ((n : Int) - 1))) ((n : Int) - 1)
termination_by n
decreasing_by decreases

def keccak_f1600 (s : Seq u64) : Seq u64 :=
  keccak_rounds s 24

def keccak_p_lane (s : Seq u64) (i : Int) : u64 :=
  Seq.index (keccak_f1600 s) i

def keccak_p (s : Seq u64) : Seq u64 :=
  Seq.new LANES.toNat (fun (i : Int) => keccak_p_lane s i)

def iter_p (s : Seq u64) (k : Nat) : Seq u64 :=
  if k = 0 then s else keccak_p (iter_p s (asNat ((k : Int) - 1)))
termination_by k
decreasing_by decreases

def byte_shift (j : Int) : u64 :=
  asU 64 (8 * (j % 8))

def state_byte (s : Seq u64) (j : Int) : u8 :=
  asU 8 ((Seq.index s (j / 8) >>> (byte_shift j).toNat &&& 0xff#64).toNat : Int)

def squeezed (s : Seq u64) (rate len : Nat) : Seq u8 :=
  Seq.new len (fun (t : Int) => state_byte (iter_p s (asNat (div t (rate : Int) + 1))) (mod t
      (rate : Int)))

def place (tiled : Bool) (n : Nat) (k j : Int) : Int :=
  if tiled = true then 64 * (j / 8) + 8 * k + j % 8 else k * (n : Int) + j

def is_sa (tiled : Bool) (n : Nat) (a : Int → Int → Int) (s out : Seq u8) : Prop :=
  ∀ (k j : Int), 0 ≤ k ∧ k < 8 ∧ 0 ≤ j ∧ j < (n : Int) → word out (place tiled n k j) = dot n (fun
      (i : Int) => word s (k * (n : Int) + i)) (fun (i : Int) => a i j) % 65536

def group (a : Seq u64) (k : Int) : Seq u64 :=
  Seq.subrange a ((LANES.toNat : Int) * k) ((LANES.toNat : Int) * k + (LANES.toNat : Int))

def Seq.take {A : Type} (self : Seq A) (n : Int) : Seq A :=
  Seq.subrange self 0 n

def xor_block (s : Seq u64) (p : Seq u8) : Seq u64 :=
  Seq.new LANES.toNat (fun (l : Int) => if 8 * l + 8 ≤ (Seq.len p : Int) then Seq.index s l ^^^
      le64_at p (8 * l) else Seq.index s l)

def Seq.skip {A : Type} (self : Seq A) (n : Int) : Seq A :=
  Seq.subrange self n (Seq.len self : Int)

def absorb_blocks (s : Seq u64) (p : Seq u8) (r : Nat) : Seq u64 :=
  if r = 0 ∨ Seq.len p < r then s else absorb_blocks (keccak_p (xor_block s (Seq.take p (r : Int))))
      (Seq.skip p (r : Int)) r
termination_by Seq.len p
decreasing_by decreases

inductive ShakeRows where
  | Zmm
  | Vl
  | Avx2
  deriving DecidableEq

def shake_lanes (form : ShakeRows) : Nat :=
  if form = ShakeRows.Zmm then 8 else 4

def row_input (seed_a : Seq u8) (i : Int) : Seq u8 :=
  Seq.add [asU 8 (i % 256), asU 8 (i / 256)] seed_a

abbrev RATE_128 : usize :=
  168#64

abbrev SHAKE_PAD : u8 :=
  0x1f#8

def zero_lanes : Seq u64 :=
  Seq.new LANES.toNat (fun (_i : Int) => 0#64)

def pad (m : Seq u8) (r : Nat) (ds : u8) : Seq u8 :=
  let q : Int := (r : Int) - mod (Seq.len m : Int) (r : Int)
  Seq.add m (Seq.new (asNat q) (fun (i : Int) => (if i = 0 then ds else 0#8) |||
      (if i = q - 1 then 0x80#8 else 0#8)))

def state_bytes (s : Seq u64) (n : Nat) : Seq u8 :=
  Seq.new n (fun (j : Int) => state_byte s j)

def squeeze (s : Seq u64) (r outlen : Nat) : Seq u8 :=
  if r = 0 ∨ outlen ≤ r then state_bytes s outlen else Seq.add (state_bytes s r) (squeeze
      (keccak_p s) r (asNat ((outlen : Int) - (r : Int))))
termination_by outlen
decreasing_by decreases

def sponge (m : Seq u8) (r : Nat) (ds : u8) (outlen : Nat) : Seq u8 :=
  squeeze (absorb_blocks zero_lanes (pad m r ds) r) r outlen

def shake128 (m : Seq u8) (outlen : Nat) : Seq u8 :=
  sponge m RATE_128.toNat SHAKE_PAD outlen

inductive RowsForm where
  | Vnni
  | VnniYmm
  | Avx2
  deriving DecidableEq

def stored (rows : Seq u8) (stride : Nat) : Int → Int → Int :=
  fun (r j : Int) => ((Seq.index rows (r * (stride : Int) + 2 * j)).toNat : Int) + 256 * ((Seq.index
      rows (r * (stride : Int) + 2 * j + 1)).toNat : Int)

def rows_per_call (form : RowsForm) : Nat :=
  if form = RowsForm.Avx2 then 4 else 8

def adds_rows (tiled : Bool) (n : Nat) (a : Int → Int → Int) (first : Int) (count : Nat)
    (s before after : Seq u8) : Prop :=
  ∀ (k j : Int), 0 ≤ k ∧ k < 8 ∧ 0 ≤ j ∧ j < (n : Int) → word after (place tiled n k j) = (word
      before (place tiled n k j) + dot count (fun (r : Int) => word s (k * (n : Int) + first + r))
      (fun (r : Int) => a r j)) % 65536

inductive Layout where
  | Mla
  | Dot
  deriving DecidableEq

abbrev small (w : Int) : Prop :=
  w ≤ 12 ∨ (65536 : Int) - 12 ≤ w

def all_small (m : Seq u8) : Prop :=
  ∀ (i : Int), 0 ≤ i ∧ i < ((Seq.len m / 2 : Nat) : Int) → small (word m i)

def holds_operand (layout : Layout) (table s : Seq u8) (n : Nat) : Prop :=
  match layout with
  | .Mla => (∀ (k i : Int), 0 ≤ k ∧ k < 8 ∧ 0 ≤ i ∧ i < (n : Int) → word table (16 * i + 8 + k) =
      word s (k * (n : Int) + i))
  | .Dot => (∀ (k i : Int), 0 ≤ k ∧ k < 8 ∧ 0 ≤ i ∧ i < (n : Int) → ((Seq.index table (128 * (i / 4)
      + 64 + 4 * k + i % 4)).toNat : Int) = word s (k * (n : Int) + i) % 256) ∧ (∀ (k : Int), 0 ≤ k
      ∧ k < 8 → word table (((16 * n + 120 : Nat) : Int) + k) = 128 * sum n (fun (i : Int) => word s
      (k * (n : Int) + i)) % 65536)

def two_rounds (rk block : Seq u8) : Seq u8 :=
  mix_columns (shift_rows (sub_bytes (rounds block rk 1)))

def index_term (rk : Seq u8) (by_column : Bool) (i : Int) : Seq u8 :=
  let block : Seq u8 := if by_column = true then aes_input 0 i else aes_input i 0
  add_round_key (two_rounds rk block) (two_rounds rk (aes_input 0 0))

def holds_terms (layout : Layout) (table rk : Seq u8) (by_column : Bool) (n : Nat) : Prop :=
  ∀ (i : Int), 0 ≤ i ∧ i < (n : Int) → (
    let at_ : Int := match layout with
      | .Mla => 32 * i
      | .Dot => 128 * (i / 4) + 16 * (i % 4)
    Seq.subrange table at_ (at_ + 16) = index_term rk by_column i)

def is_sa_tile (n : Nat) (a : Int → Int → Int) (first : Int) (s out : Seq u8) : Prop :=
  ∀ (k t : Int), 0 ≤ k ∧ k < 8 ∧ 0 ≤ t ∧ t < 8 → word out (8 * k + t) = dot n (fun (i : Int) => word
      s (k * (n : Int) + i)) (fun (i : Int) => a i (first + t)) % 65536

def permuted (before after : Seq u64) : Prop :=
  Seq.len after = Seq.len before ∧ (∀ (u : Int), 0 ≤ u ∧ u < ((Seq.len before / 25 : Nat) : Int) →
      group after u = keccak_p (group before u))

def tile_rows (layout : Layout) : Nat :=
  if layout = Layout.Mla then 8 else 4

inductive Squeeze where
  | Two
  | Three
  | Four
  deriving DecidableEq

def squeeze_lanes (form : Squeeze) : Nat :=
  if form = Squeeze.Two then 2 else if form = Squeeze.Three then 3 else 4

/-! ## Contracts -/

def sample.requires (x table : Seq u8) : Prop :=
  (0 < Seq.len x ∧ Seq.len x ≤ 65536) ∧
  Seq.len x % 128 = 0 ∧
  (∀ (i : Int), 0 ≤ i ∧ i < 12 → word table i ≤ 32767)

def sample.ensures (x table : Seq u8) (x' : Seq u8) : Prop :=
  Seq.len x' = Seq.len x ∧
  samples table x x'

def sample (x : Slice) (table : usize) : Contract where
  reads := [u8.region ⟨table, 24⟩]
  writes := [u8.region x]
  requires mem := sample.requires (u8.view x mem) (u8.view ⟨table, 24⟩ mem)
  ensures mem mem' := sample.ensures (u8.view x mem) (u8.view ⟨table, 24⟩ mem) (u8.view x mem')

def aes_as.requires (form : AesForm) (out st rk stream scratch : Seq u8) (n blocks rate : usize) :
    Prop :=
  valid_n n.toNat ∧
  (Seq.len out : Int) = 16 * (n.toNat : Int) ∧
  (Seq.len st : Int) = 16 * (n.toNat : Int) ∧
  (Seq.len scratch : Int) = 30976 + 16 * (n.toNat : Int) ∧
  (rate.toNat = 136 ∨ rate.toNat = 168) ∧
  blocks.toNat ≤ riding_blocks n.toNat ∧
  (Seq.len stream : Int) = (blocks.toNat : Int) * (rate.toNat : Int)

def aes_as.ensures (form : AesForm) (out st rk stream scratch : Seq u8) (n blocks rate : usize)
    (out' stream' scratch' : Seq u8) : Prop :=
  Seq.len out' = Seq.len out ∧
  Seq.len scratch' = Seq.len scratch ∧
  is_as n.toNat (aes_matrix rk) 0 n.toNat st out' ∧
  Seq.len stream' = Seq.len stream ∧
  stream' = squeezed (lanes scratch) rate.toNat (Seq.len stream)

def aes_as (form : AesForm) (out st : Slice) (rk : usize) (stream scratch : Slice)
    (n blocks rate : usize) : Contract where
  reads := [u8.region st, u8.region ⟨rk, 176⟩]
  writes := [u8.region out, u8.region stream, u8.region scratch]
  requires mem := aes_as.requires form (u8.view out mem) (u8.view st mem) (u8.view ⟨rk, 176⟩ mem)
      (u8.view stream mem) (u8.view scratch mem) n blocks rate
  ensures mem mem' := aes_as.ensures form (u8.view out mem) (u8.view st mem) (u8.view ⟨rk, 176⟩ mem)
      (u8.view stream mem) (u8.view scratch mem) n blocks rate (u8.view out mem')
      (u8.view stream mem') (u8.view scratch mem')

def aes_sa.requires (form : AesForm) (out s rk stream scratch : Seq u8) (n blocks rate : usize) :
    Prop :=
  valid_n n.toNat ∧
  (Seq.len out : Int) = 16 * (n.toNat : Int) ∧
  (Seq.len s : Int) = 16 * (n.toNat : Int) ∧
  (Seq.len scratch : Int) = 30976 + 16 * (n.toNat : Int) ∧
  (rate.toNat = 136 ∨ rate.toNat = 168) ∧
  blocks.toNat ≤ riding_blocks n.toNat ∧
  (Seq.len stream : Int) = (blocks.toNat : Int) * (rate.toNat : Int)

def aes_sa.ensures (form : AesForm) (out s rk stream scratch : Seq u8) (n blocks rate : usize)
    (out' stream' scratch' : Seq u8) : Prop :=
  Seq.len out' = Seq.len out ∧
  Seq.len scratch' = Seq.len scratch ∧
  is_sa false n.toNat (aes_matrix rk) s out' ∧
  Seq.len stream' = Seq.len stream ∧
  stream' = squeezed (lanes scratch) rate.toNat (Seq.len stream)

def aes_sa (form : AesForm) (out s : Slice) (rk : usize) (stream scratch : Slice)
    (n blocks rate : usize) : Contract where
  reads := [u8.region s, u8.region ⟨rk, 176⟩]
  writes := [u8.region out, u8.region stream, u8.region scratch]
  requires mem := aes_sa.requires form (u8.view out mem) (u8.view s mem) (u8.view ⟨rk, 176⟩ mem)
      (u8.view stream mem) (u8.view scratch mem) n blocks rate
  ensures mem mem' := aes_sa.ensures form (u8.view out mem) (u8.view s mem) (u8.view ⟨rk, 176⟩ mem)
      (u8.view stream mem) (u8.view scratch mem) n blocks rate (u8.view out mem')
      (u8.view stream mem') (u8.view scratch mem')

def sponge2.requires (states : Seq u64) (input out : Seq u8) (blocks rate_in rate_out : usize) :
    Prop :=
  (1 ≤ blocks.toNat ∧ blocks.toNat ≤ 1024) ∧
  (rate_in.toNat = 0 ∨ rate_in.toNat = 136 ∨ rate_in.toNat = 168) ∧
  (rate_out.toNat = 0 ∨ rate_out.toNat = 136 ∨ rate_out.toNat = 168) ∧
  (Seq.len input : Int) = (blocks.toNat : Int) * (rate_in.toNat : Int) ∧
  (Seq.len out : Int) = (blocks.toNat : Int) * (rate_out.toNat : Int)

def sponge2.ensures (states : Seq u64) (input out : Seq u8) (blocks rate_in rate_out : usize)
    (states' : Seq u64) (out' : Seq u8) : Prop :=
  Seq.len out' = Seq.len out ∧
  (rate_in.toNat ≠ 0 → group states' 0 = absorb_blocks (group states 0) input rate_in.toNat) ∧
  (rate_out.toNat ≠ 0 → out' = squeezed (group states 1) rate_out.toNat (Seq.len out)) ∧
  group states' 1 = iter_p (group states 1) blocks.toNat

def sponge2 (states : usize) (input out : Slice) (blocks rate_in rate_out : usize) : Contract where
  reads := [u8.region input]
  writes := [u64.region ⟨states, 50⟩, u8.region out]
  requires mem := sponge2.requires (u64.view ⟨states, 50⟩ mem) (u8.view input mem) (u8.view out mem)
      blocks rate_in rate_out
  ensures mem mem' := sponge2.ensures (u64.view ⟨states, 50⟩ mem) (u8.view input mem)
      (u8.view out mem) blocks rate_in rate_out (u64.view ⟨states, 50⟩ mem') (u8.view out mem')

def shake_rows.requires (form : ShakeRows) (out seed : Seq u8) (first blocks stride : usize) :
    Prop :=
  (1 ≤ blocks.toNat ∧ blocks.toNat ≤ 16) ∧
  (168 * (blocks.toNat : Int) + 8 ≤ (stride.toNat : Int) ∧ stride.toNat ≤ 4096) ∧
  (Seq.len out : Int) = (shake_lanes form : Int) * (stride.toNat : Int) ∧
  (first.toNat : Int) + (shake_lanes form : Int) ≤ 65536

def shake_rows.ensures (form : ShakeRows) (out seed : Seq u8) (first blocks stride : usize)
    (out' : Seq u8) : Prop :=
  Seq.len out' = Seq.len out ∧
  (∀ (r : Int), 0 ≤ r ∧ r < (shake_lanes form : Int) → Seq.subrange out' (r * (stride.toNat : Int))
      (r * (stride.toNat : Int) + 168 * (blocks.toNat : Int)) = shake128 (row_input seed
      ((first.toNat : Int) + r)) (asNat (168 * (blocks.toNat : Int))))

def shake_rows (form : ShakeRows) (out : Slice) (seed first blocks stride : usize) : Contract where
  reads := [u8.region ⟨seed, 16⟩]
  writes := [u8.region out]
  requires mem := shake_rows.requires form (u8.view out mem) (u8.view ⟨seed, 16⟩ mem) first blocks
      stride
  ensures mem mem' := shake_rows.ensures form (u8.view out mem) (u8.view ⟨seed, 16⟩ mem) first
      blocks stride (u8.view out mem')

def rows_as.requires (form : RowsForm) (out st rows : Seq u8) (n stride count : usize) : Prop :=
  valid_n n.toNat ∧
  (count.toNat = 4 ∨ count.toNat = 8) ∧
  (Seq.len out : Int) = 16 * (count.toNat : Int) ∧
  (Seq.len st : Int) = 16 * (n.toNat : Int) ∧
  (2 * (n.toNat : Int) ≤ (stride.toNat : Int) ∧ stride.toNat ≤ 4096) ∧
  (Seq.len rows : Int) = (count.toNat : Int) * (stride.toNat : Int)

def rows_as.ensures (form : RowsForm) (out st rows : Seq u8) (n stride count : usize)
    (out' : Seq u8) : Prop :=
  Seq.len out' = Seq.len out ∧
  is_as n.toNat (stored rows stride.toNat) 0 count.toNat st out'

def rows_as (form : RowsForm) (out st rows : Slice) (n stride count : usize) : Contract where
  reads := [u8.region st, u8.region rows]
  writes := [u8.region out]
  requires mem := rows_as.requires form (u8.view out mem) (u8.view st mem) (u8.view rows mem) n
      stride count
  ensures mem mem' := rows_as.ensures form (u8.view out mem) (u8.view st mem) (u8.view rows mem) n
      stride count (u8.view out mem')

def rows_sa.requires (form : RowsForm) (out s : Seq u8) (first : usize) (rows : Seq u8)
    (n stride : usize) : Prop :=
  valid_n n.toNat ∧
  (Seq.len out : Int) = 16 * (n.toNat : Int) ∧
  (Seq.len s : Int) = 16 * (n.toNat : Int) ∧
  (first.toNat : Int) + (rows_per_call form : Int) ≤ (n.toNat : Int) ∧
  (2 * (n.toNat : Int) ≤ (stride.toNat : Int) ∧ stride.toNat ≤ 4096) ∧
  (Seq.len rows : Int) = (rows_per_call form : Int) * (stride.toNat : Int)

def rows_sa.ensures (form : RowsForm) (out s : Seq u8) (first : usize) (rows : Seq u8)
    (n stride : usize) (out' : Seq u8) : Prop :=
  Seq.len out' = Seq.len out ∧
  adds_rows false n.toNat (stored rows stride.toNat) (first.toNat : Int) (rows_per_call form) s out
      out'

def rows_sa (form : RowsForm) (out s : Slice) (first : usize) (rows : Slice) (n stride : usize) :
    Contract where
  reads := [u8.region s, u8.region rows]
  writes := [u8.region out]
  requires mem := rows_sa.requires form (u8.view out mem) (u8.view s mem) first (u8.view rows mem) n
      stride
  ensures mem mem' := rows_sa.ensures form (u8.view out mem) (u8.view s mem) first
      (u8.view rows mem) n stride (u8.view out mem')

def prepare.requires (layout : Layout) (table s rk : Seq u8) (n : usize) (by_column : Bool) :
    Prop :=
  valid_n n.toNat ∧
  (Seq.len table : Int) = 32 * (n.toNat : Int) + 256 ∧
  (Seq.len s : Int) = 16 * (n.toNat : Int) ∧
  all_small s

def prepare.ensures (layout : Layout) (table s rk : Seq u8) (n : usize) (by_column : Bool)
    (table' : Seq u8) : Prop :=
  Seq.len table' = Seq.len table ∧
  holds_operand layout table' s n.toNat ∧
  holds_terms layout table' rk by_column n.toNat

def prepare (layout : Layout) (table s : Slice) (rk n : usize) (by_column : Bool) : Contract where
  reads := [u8.region s, u8.region ⟨rk, 176⟩]
  writes := [u8.region table]
  requires mem := prepare.requires layout (u8.view table mem) (u8.view s mem)
      (u8.view ⟨rk, 176⟩ mem) n by_column
  ensures mem mem' := prepare.ensures layout (u8.view table mem) (u8.view s mem)
      (u8.view ⟨rk, 176⟩ mem) n by_column (u8.view table mem')

def sa_tile.requires (layout : Layout) (out table rk : Seq u8) (n first : usize) (states : Seq u64)
    (s : Seq u8) : Prop :=
  valid_n n.toNat ∧
  (Seq.len table : Int) = 32 * (n.toNat : Int) + 256 ∧
  (Seq.len s : Int) = 16 * (n.toNat : Int) ∧
  all_small s ∧
  holds_operand layout table s n.toNat ∧
  holds_terms layout table rk false n.toNat ∧
  Seq.len out = 128 ∧
  first.toNat % 8 = 0 ∧
  first.toNat < n.toNat ∧
  (Seq.len states = 0 ∨ Seq.len states = 25 ∨ Seq.len states = 50)

def sa_tile.ensures (layout : Layout) (out table rk : Seq u8) (n first : usize) (states : Seq u64)
    (s : Seq u8) (out' table' : Seq u8) (states' : Seq u64) : Prop :=
  Seq.len out' = 128 ∧
  Seq.len table' = Seq.len table ∧
  holds_operand layout table' s n.toNat ∧
  holds_terms layout table' rk false n.toNat ∧
  is_sa_tile n.toNat (aes_matrix rk) (first.toNat : Int) s out' ∧
  Seq.len states' = Seq.len states ∧
  permuted states states'

def sa_tile (layout : Layout) (out table : Slice) (rk n first : usize) (states : Slice)
    (s : Seq u8) : Contract where
  reads := [u8.region ⟨rk, 176⟩]
  writes := [u8.region out, u8.region table, u64.region states]
  requires mem := sa_tile.requires layout (u8.view out mem) (u8.view table mem)
      (u8.view ⟨rk, 176⟩ mem) n first (u64.view states mem) s
  ensures mem mem' := sa_tile.ensures layout (u8.view out mem) (u8.view table mem)
      (u8.view ⟨rk, 176⟩ mem) n first (u64.view states mem) s (u8.view out mem')
      (u8.view table mem') (u64.view states mem')

def as_tile.requires (layout : Layout) (out table rk : Seq u8) (n first : usize) (states : Seq u64)
    (s : Seq u8) : Prop :=
  valid_n n.toNat ∧
  (Seq.len table : Int) = 32 * (n.toNat : Int) + 256 ∧
  (Seq.len s : Int) = 16 * (n.toNat : Int) ∧
  all_small s ∧
  holds_operand layout table s n.toNat ∧
  holds_terms layout table rk true n.toNat ∧
  Seq.len out = 16 * tile_rows layout ∧
  (first.toNat : Int) + (tile_rows layout : Int) ≤ (n.toNat : Int) ∧
  (Seq.len states = 0 ∨ Seq.len states = 25 ∨ Seq.len states = 50 ∧ layout = Layout.Mla)

def as_tile.ensures (layout : Layout) (out table rk : Seq u8) (n first : usize) (states : Seq u64)
    (s : Seq u8) (out' : Seq u8) (states' : Seq u64) : Prop :=
  Seq.len out' = Seq.len out ∧
  is_as n.toNat (aes_matrix rk) (first.toNat : Int) (tile_rows layout) s out' ∧
  Seq.len states' = Seq.len states ∧
  permuted states states'

def as_tile (layout : Layout) (out table : Slice) (rk n first : usize) (states : Slice)
    (s : Seq u8) : Contract where
  reads := [u8.region table, u8.region ⟨rk, 176⟩]
  writes := [u8.region out, u64.region states]
  requires mem := as_tile.requires layout (u8.view out mem) (u8.view table mem)
      (u8.view ⟨rk, 176⟩ mem) n first (u64.view states mem) s
  ensures mem mem' := as_tile.ensures layout (u8.view out mem) (u8.view table mem)
      (u8.view ⟨rk, 176⟩ mem) n first (u64.view states mem) s (u8.view out mem')
      (u64.view states mem')

def table_rows_as.requires (layout : Layout) (out rows : Seq u8) (stride : usize) (table : Seq u8)
    (n : usize) (s : Seq u8) : Prop :=
  valid_n n.toNat ∧
  (Seq.len table : Int) = 32 * (n.toNat : Int) + 256 ∧
  (Seq.len s : Int) = 16 * (n.toNat : Int) ∧
  all_small s ∧
  holds_operand layout table s n.toNat ∧
  Seq.len out = 64 ∧
  (2 * (n.toNat : Int) ≤ (stride.toNat : Int) ∧ stride.toNat ≤ 4096) ∧
  (Seq.len rows : Int) = 4 * (stride.toNat : Int)

def table_rows_as.ensures (layout : Layout) (out rows : Seq u8) (stride : usize) (table : Seq u8)
    (n : usize) (s : Seq u8) (out' : Seq u8) : Prop :=
  Seq.len out' = 64 ∧
  is_as n.toNat (stored rows stride.toNat) 0 4 s out'

def table_rows_as (layout : Layout) (out rows : Slice) (stride : usize) (table : Slice) (n : usize)
    (s : Seq u8) : Contract where
  reads := [u8.region rows, u8.region table]
  writes := [u8.region out]
  requires mem := table_rows_as.requires layout (u8.view out mem) (u8.view rows mem) stride
      (u8.view table mem) n s
  ensures mem mem' := table_rows_as.ensures layout (u8.view out mem) (u8.view rows mem) stride
      (u8.view table mem) n s (u8.view out mem')

def table_rows_sa.requires (layout : Layout) (out rows : Seq u8) (stride : usize) (table : Seq u8)
    (first n count : usize) (s : Seq u8) : Prop :=
  valid_n n.toNat ∧
  (Seq.len table : Int) = 32 * (n.toNat : Int) + 256 ∧
  (Seq.len s : Int) = 16 * (n.toNat : Int) ∧
  all_small s ∧
  holds_operand layout table s n.toNat ∧
  (Seq.len out : Int) = 16 * (n.toNat : Int) ∧
  first.toNat % 4 = 0 ∧
  count.toNat % 4 = 0 ∧
  (4 ≤ count.toNat ∧ count.toNat ≤ 24) ∧
  (first.toNat : Int) + (count.toNat : Int) ≤ (n.toNat : Int) ∧
  (2 * (n.toNat : Int) ≤ (stride.toNat : Int) ∧ stride.toNat ≤ 4096) ∧
  (Seq.len rows : Int) = (count.toNat : Int) * (stride.toNat : Int)

def table_rows_sa.ensures (layout : Layout) (out rows : Seq u8) (stride : usize) (table : Seq u8)
    (first n count : usize) (s : Seq u8) (out' : Seq u8) : Prop :=
  Seq.len out' = Seq.len out ∧
  adds_rows true n.toNat (stored rows stride.toNat) (first.toNat : Int) count.toNat s out out'

def table_rows_sa (layout : Layout) (out rows : Slice) (stride : usize) (table : Slice)
    (first n count : usize) (s : Seq u8) : Contract where
  reads := [u8.region rows, u8.region table]
  writes := [u8.region out]
  requires mem := table_rows_sa.requires layout (u8.view out mem) (u8.view rows mem) stride
      (u8.view table mem) first n count s
  ensures mem mem' := table_rows_sa.ensures layout (u8.view out mem) (u8.view rows mem) stride
      (u8.view table mem) first n count s (u8.view out mem')

def squeeze_rows.requires (form : Squeeze) (out : Seq u8) (stride : usize) (states : Seq u64)
    (blocks : usize) : Prop :=
  (1 ≤ blocks.toNat ∧ blocks.toNat ≤ 16) ∧
  (168 * (blocks.toNat : Int) ≤ (stride.toNat : Int) ∧ stride.toNat ≤ 4096) ∧
  Seq.len states = 25 * squeeze_lanes form ∧
  (Seq.len out : Int) = (squeeze_lanes form : Int) * (stride.toNat : Int)

def squeeze_rows.ensures (form : Squeeze) (out : Seq u8) (stride : usize) (states : Seq u64)
    (blocks : usize) (out' : Seq u8) : Prop :=
  Seq.len out' = Seq.len out ∧
  (∀ (r : Int), 0 ≤ r ∧ r < (squeeze_lanes form : Int) → Seq.subrange out' (r *
      (stride.toNat : Int)) (r * (stride.toNat : Int) + 168 * (blocks.toNat : Int)) = squeezed
      (group states r) 168 (asNat (168 * (blocks.toNat : Int))))

def squeeze_rows (form : Squeeze) (out : Slice) (stride : usize) (states : Slice) (blocks : usize) :
    Contract where
  reads := [u64.region states]
  writes := [u8.region out]
  requires mem := squeeze_rows.requires form (u8.view out mem) stride (u64.view states mem) blocks
  ensures mem mem' := squeeze_rows.ensures form (u8.view out mem) stride (u64.view states mem)
      blocks (u8.view out mem')

def kernel_permute.requires (a : Seq u64) : Prop :=
  Seq.len a = LANES.toNat

def kernel_permute.ensures (a : Seq u64) (a' : Seq u64) : Prop :=
  a' = keccak_p a

def kernel_permute (a : usize) : Contract where
  reads := []
  writes := [u64.region ⟨a, 25⟩]
  requires mem := kernel_permute.requires (u64.view ⟨a, 25⟩ mem)
  ensures mem mem' := kernel_permute.ensures (u64.view ⟨a, 25⟩ mem) (u64.view ⟨a, 25⟩ mem')

def kernel_permute_pair.requires (a : Seq u64) : Prop :=
  True

def kernel_permute_pair.ensures (a : Seq u64) (a' : Seq u64) : Prop :=
  group a' 0 = keccak_p (group a 0) ∧
  group a' 1 = keccak_p (group a 1)

def kernel_permute_pair (a : usize) : Contract where
  reads := []
  writes := [u64.region ⟨a, 50⟩]
  requires mem := kernel_permute_pair.requires (u64.view ⟨a, 50⟩ mem)
  ensures mem mem' := kernel_permute_pair.ensures (u64.view ⟨a, 50⟩ mem) (u64.view ⟨a, 50⟩ mem')

/-! ## Lemmas of vstd -/

def lemma_seq_new_len : Prop :=
  ∀ {A : Type} [Inhabited A] (len : Nat) (f : Int → A),
    Seq.len (Seq.new len f) = len

def lemma_seq_new_index : Prop :=
  ∀ {A : Type} [Inhabited A] (len : Nat) (f : Int → A) (i : Int),
    0 ≤ i ∧ i < (len : Int) →
    Seq.index (Seq.new len f) i = f i

def lemma_seq_add_len : Prop :=
  ∀ {A : Type} [Inhabited A] (s1 s2 : Seq A),
    Seq.len (Seq.add s1 s2) = Seq.len s1 + Seq.len s2

def lemma_seq_add_index1 : Prop :=
  ∀ {A : Type} [Inhabited A] (s1 s2 : Seq A) (i : Int),
    i < (Seq.len s1 : Int) →
    Seq.index (Seq.add s1 s2) i = Seq.index s1 i

def lemma_seq_add_index2 : Prop :=
  ∀ {A : Type} [Inhabited A] (s1 s2 : Seq A) (i : Int),
    (Seq.len s1 : Int) ≤ i ∧ i < ((Seq.len s1 + Seq.len s2 : Nat) : Int) →
    Seq.index (Seq.add s1 s2) i = Seq.index s2 (i - (Seq.len s1 : Int))

def lemma_seq_subrange_len : Prop :=
  ∀ {A : Type} [Inhabited A] (s : Seq A) (j k : Int),
    0 ≤ j ∧ j ≤ k ∧ k ≤ (Seq.len s : Int) →
    (Seq.len (Seq.subrange s j k) : Int) = k - j

def lemma_seq_subrange_index : Prop :=
  ∀ {A : Type} [Inhabited A] (s : Seq A) (j k i : Int),
    0 ≤ j ∧ j ≤ k ∧ k ≤ (Seq.len s : Int) →
    0 ≤ i ∧ i < k - j →
    Seq.index (Seq.subrange s j k) i = Seq.index s (i + j)

def lemma_seq_two_subranges_index : Prop :=
  ∀ {A : Type} [Inhabited A] (s : Seq A) (j k1 k2 i : Int),
    0 ≤ j ∧ j ≤ k1 ∧ k1 ≤ (Seq.len s : Int) →
    0 ≤ j ∧ j ≤ k2 ∧ k2 ≤ (Seq.len s : Int) →
    0 ≤ i ∧ i < k1 - j →
    0 ≤ i ∧ i < k2 - j →
    Seq.index (Seq.subrange s j k1) i = Seq.index (Seq.subrange s j k2) i

def lemma_seq_update_len : Prop :=
  ∀ {A : Type} [Inhabited A] (s : Seq A) (i : Int) (a : A),
    Seq.len (Seq.update s i a) = Seq.len s

def lemma_seq_update_same : Prop :=
  ∀ {A : Type} [Inhabited A] (s : Seq A) (i : Int) (a : A),
    0 ≤ i ∧ i < (Seq.len s : Int) →
    Seq.index (Seq.update s i a) i = a

def lemma_seq_update_different : Prop :=
  ∀ {A : Type} [Inhabited A] (s : Seq A) (i1 i2 : Int) (a : A),
    i1 ≠ i2 →
    Seq.index (Seq.update s i2 a) i1 = Seq.index s i1

def lemma_seq_ext_equal : Prop :=
  ∀ {A : Type} [Inhabited A] (s1 s2 : Seq A),
    (s1 = s2 ↔ Seq.len s1 = Seq.len s2 ∧ (∀ (i : Int), 0 ≤ i ∧ i < (Seq.len s1 : Int) → Seq.index s1
        i = Seq.index s2 i))

end FrodoAsm.Verus
