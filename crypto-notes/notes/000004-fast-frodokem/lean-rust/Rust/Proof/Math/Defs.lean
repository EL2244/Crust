import Rust.Proof.Basic

/-! The auxiliary spec functions of the Verus proofs. -/

set_option linter.unusedVariables false

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

def be64_byte (v : u64) (k : Int) : u8 :=
  if k = 0 then asU 8 ((v >>> 56).toNat : Int) else if k = 1 then asU 8 ((v >>> 48 &&& 0xff#64).toNat : Int) else if k = 2 then asU 8 ((v >>> 40 &&& 0xff#64).toNat : Int) else if k = 3 then asU 8 ((v >>> 32 &&& 0xff#64).toNat : Int) else if k = 4 then asU 8 ((v >>> 24 &&& 0xff#64).toNat : Int) else if k = 5 then asU 8 ((v >>> 16 &&& 0xff#64).toNat : Int) else if k = 6 then asU 8 ((v >>> 8 &&& 0xff#64).toNat : Int) else asU 8 ((v &&& 0xff#64).toNat : Int)

def be64_at (b : Seq u8) (i : Int) : u64 :=
  asU 64 ((Seq.index b i).toNat : Int) <<< 56 ||| asU 64 ((Seq.index b (i + 1)).toNat : Int) <<< 48 ||| asU 64 ((Seq.index b (i + 2)).toNat : Int) <<< 40 ||| asU 64 ((Seq.index b (i + 3)).toNat : Int) <<< 32 ||| asU 64 ((Seq.index b (i + 4)).toNat : Int) <<< 24 ||| asU 64 ((Seq.index b (i + 5)).toNat : Int) <<< 16 ||| asU 64 ((Seq.index b (i + 6)).toNat : Int) <<< 8 ||| asU 64 ((Seq.index b (i + 7)).toNat : Int)

def affine_inverse (s : u8) : u8 :=
  (s <<< 1 ||| s >>> 7) ^^^ (s <<< 3 ||| s >>> 5) ^^^ (s <<< 6 ||| s >>> 2) ^^^ 5#8

def entry_inverts (b : u8) : Prop :=
  let c : u8 := affine_inverse (Seq.index [0x63#8, 0x7c#8, 0x77#8, 0x7b#8, 0xf2#8, 0x6b#8, 0x6f#8, 0xc5#8, 0x30#8, 1#8, 0x67#8, 0x2b#8, 0xfe#8, 0xd7#8, 0xab#8, 0x76#8, 0xca#8, 0x82#8, 0xc9#8, 0x7d#8, 0xfa#8, 0x59#8, 0x47#8, 0xf0#8, 0xad#8, 0xd4#8, 0xa2#8, 0xaf#8, 0x9c#8, 0xa4#8, 0x72#8, 0xc0#8, 0xb7#8, 0xfd#8, 0x93#8, 0x26#8, 0x36#8, 0x3f#8, 0xf7#8, 0xcc#8, 0x34#8, 0xa5#8, 0xe5#8, 0xf1#8, 0x71#8, 0xd8#8, 0x31#8, 0x15#8, 4#8, 0xc7#8, 0x23#8, 0xc3#8, 0x18#8, 0x96#8, 5#8, 0x9a#8, 7#8, 0x12#8, 0x80#8, 0xe2#8, 0xeb#8, 0x27#8, 0xb2#8, 0x75#8, 9#8, 0x83#8, 0x2c#8, 0x1a#8, 0x1b#8, 0x6e#8, 0x5a#8, 0xa0#8, 0x52#8, 0x3b#8, 0xd6#8, 0xb3#8, 0x29#8, 0xe3#8, 0x2f#8, 0x84#8, 0x53#8, 0xd1#8, 0#8, 0xed#8, 0x20#8, 0xfc#8, 0xb1#8, 0x5b#8, 0x6a#8, 0xcb#8, 0xbe#8, 0x39#8, 0x4a#8, 0x4c#8, 0x58#8, 0xcf#8, 0xd0#8, 0xef#8, 0xaa#8, 0xfb#8, 0x43#8, 0x4d#8, 0x33#8, 0x85#8, 0x45#8, 0xf9#8, 2#8, 0x7f#8, 0x50#8, 0x3c#8, 0x9f#8, 0xa8#8, 0x51#8, 0xa3#8, 0x40#8, 0x8f#8, 0x92#8, 0x9d#8, 0x38#8, 0xf5#8, 0xbc#8, 0xb6#8, 0xda#8, 0x21#8, 0x10#8, 0xff#8, 0xf3#8, 0xd2#8, 0xcd#8, 0xc#8, 0x13#8, 0xec#8, 0x5f#8, 0x97#8, 0x44#8, 0x17#8, 0xc4#8, 0xa7#8, 0x7e#8, 0x3d#8, 0x64#8, 0x5d#8, 0x19#8, 0x73#8, 0x60#8, 0x81#8, 0x4f#8, 0xdc#8, 0x22#8, 0x2a#8, 0x90#8, 0x88#8, 0x46#8, 0xee#8, 0xb8#8, 0x14#8, 0xde#8, 0x5e#8, 0xb#8, 0xdb#8, 0xe0#8, 0x32#8, 0x3a#8, 0xa#8, 0x49#8, 6#8, 0x24#8, 0x5c#8, 0xc2#8, 0xd3#8, 0xac#8, 0x62#8, 0x91#8, 0x95#8, 0xe4#8, 0x79#8, 0xe7#8, 0xc8#8, 0x37#8, 0x6d#8, 0x8d#8, 0xd5#8, 0x4e#8, 0xa9#8, 0x6c#8, 0x56#8, 0xf4#8, 0xea#8, 0x65#8, 0x7a#8, 0xae#8, 8#8, 0xba#8, 0x78#8, 0x25#8, 0x2e#8, 0x1c#8, 0xa6#8, 0xb4#8, 0xc6#8, 0xe8#8, 0xdd#8, 0x74#8, 0x1f#8, 0x4b#8, 0xbd#8, 0x8b#8, 0x8a#8, 0x70#8, 0x3e#8, 0xb5#8, 0x66#8, 0x48#8, 3#8, 0xf6#8, 0xe#8, 0x61#8, 0x35#8, 0x57#8, 0xb9#8, 0x86#8, 0xc1#8, 0x1d#8, 0x9e#8, 0xe1#8, 0xf8#8, 0x98#8, 0x11#8, 0x69#8, 0xd9#8, 0x8e#8, 0x94#8, 0x9b#8, 0x1e#8, 0x87#8, 0xe9#8, 0xce#8, 0x55#8, 0x28#8, 0xdf#8, 0x8c#8, 0xa1#8, 0x89#8, 0xd#8, 0xbf#8, 0xe6#8, 0x42#8, 0x68#8, 0x41#8, 0x99#8, 0x2d#8, 0xf#8, 0xb0#8, 0x54#8, 0xbb#8, 0x16#8] (b.toNat : Int))
  if b.toNat = 0 then c.toNat = 0 else (product b c).toNat = 1

def entries_invert (from_ n : Nat) : Prop :=
  if n = 0 then True else entry_inverts (asU 8 (((from_ + n : Nat) : Int) - 1)) ∧ entries_invert from_ (asNat ((n : Int) - 1))
termination_by n
decreasing_by all_goals vdec

def masked_xtimes (b : u8) : u8 :=
  b <<< 1 ^^^ 0x1b#8 &&& 0#8 - b >>> 7

def masked_term (c i p : u8) : u8 :=
  p &&& 0#8 - (c >>> i.toNat &&& 1#8)

def masked_product (b c : u8) : u8 :=
  let x1 : u8 := masked_xtimes b
  let x2 : u8 := masked_xtimes x1
  let x3 : u8 := masked_xtimes x2
  let x4 : u8 := masked_xtimes x3
  let x5 : u8 := masked_xtimes x4
  let x6 : u8 := masked_xtimes x5
  let x7 : u8 := masked_xtimes x6
  masked_term c 0#8 b ^^^ (masked_term c 1#8 x1 ^^^ (masked_term c 2#8 x2 ^^^ (masked_term c 3#8 x3 ^^^ (masked_term c 4#8 x4 ^^^ (masked_term c 5#8 x5 ^^^ (masked_term c 6#8 x6 ^^^ masked_term c 7#8 x7))))))

def spec_blocks (n : Nat) : Nat :=
  if n = 640 then 8 else if n = 976 then 12 else 16

def holds_at (m : Seq u8) (at_ : Int) (len : Nat) (want : Seq u8) : Prop :=
  0 ≤ at_ ∧ at_ + (len : Int) ≤ (Seq.len m : Int) ∧ Seq.subrange m at_ (at_ + (len : Int)) = want

def holds_rows (rows : Seq u8) (stride : Nat) (seed : Seq u8) (first : Int) (count blocks : Nat) : Prop :=
  ∀ (r : Int), 0 ≤ r ∧ r < (count : Int) → holds_at rows (r * (stride : Int)) (168 * blocks) (shake128 (row_input seed (first + r)) (168 * blocks))

def shake_entry (seed_a : Seq u8) (n : Nat) (i j : Int) : Int :=
  word (shake128 (row_input seed_a i) (2 * n)) j

def shake_matrix (seed_a : Seq u8) (n : Nat) : Int → Int → Int :=
  fun (i j : Int) => shake_entry seed_a n i j

def agrees (n : Nat) (a b : Int → Int → Int) (first : Int) (count : Nat) : Prop :=
  ∀ (r j : Int), 0 ≤ r ∧ r < (count : Int) ∧ 0 ≤ j ∧ j < (n : Int) → a r j = b (first + r) j

def finalized (m : Seq u8) (r : Nat) (ds : u8) : Seq u64 :=
  absorb_blocks zero_lanes (pad m r ds) r

def stream_byte (s : Seq u64) (r : Nat) (t : Int) : u8 :=
  state_byte (iter_p s (asNat (div t (r : Int)))) (mod t (r : Int))

def stream (s : Seq u64) (r n : Nat) : Seq u8 :=
  Seq.new n (fun (t : Int) => stream_byte s r t)

def signed_word (w : Int) : Int :=
  if w < 32768 then w else w - 65536

def smat (m : Seq u8) (n1 n2 : Nat) : Seq (Seq Int) :=
  matrix n1 n2 (fun (i j : Int) => signed_word (word m (i * (n2 : Int) + j)))

def shaped (c : Seq (Seq Int)) (n1 n2 : Nat) : Prop :=
  Seq.len c = n1 ∧ (∀ (i : Int), 0 ≤ i ∧ i < (n1 : Int) → Seq.len (Seq.index c i) = n2)

def is_dot8 (n : Nat) (x y out : Seq u8) : Prop :=
  ∀ (a b : Int), 0 ≤ a ∧ a < 8 ∧ 0 ≤ b ∧ b < 8 → word out (8 * a + b) = dot n (fun (j : Int) => word x (a * (n : Int) + j)) (fun (j : Int) => word y (b * (n : Int) + j)) % 65536

def mat (p : Params) (m : Seq u8) (n1 n2 : Nat) : Seq (Seq Int) :=
  matrix n1 n2 (fun (i j : Int) => mod (word m (i * (n2 : Int) + j)) (q p))

def row_of (x : Seq (Seq Int)) (i : Int) : Int → Int :=
  fun (k : Int) => Seq.index (Seq.index x i) k

def column_of (y : Seq (Seq Int)) (j : Int) : Int → Int :=
  fun (k : Int) => Seq.index (Seq.index y k) j

def samples_of (table raw : Seq u8) : Seq u8 :=
  Seq.new (Seq.len raw) (fun (t : Int) => 
    let w : Int := sample_word table (word raw (t / 2)) % 65536
    asU 8 (if t % 2 = 0 then w % 256 else w / 256))

def is_table (set : ParamSet) (table : Seq u8) : Prop :=
  Seq.len table = 24 ∧ (∀ (i : Int), 0 ≤ i ∧ i < 12 → word table i = (if i < ((params set).d : Int) then Seq.index (params set).t_x i else 32767 : Int)) ∧ (∀ (i : Int), 0 ≤ i ∧ i < 12 → word table i ≤ 32767)

def entries (set : ParamSet) (seed_a : Seq u8) : Int → Int → Int :=
  match set.prg with
  | .Aes => aes_matrix (schedule_128 seed_a)
  | .Shake => shake_matrix seed_a (params set).n

def adds_sa (n : Nat) (a : Int → Int → Int) (s before after : Seq u8) : Prop :=
  ∀ (k j : Int), 0 ≤ k ∧ k < 8 ∧ 0 ≤ j ∧ j < (n : Int) → word after (k * (n : Int) + j) = (word before (k * (n : Int) + j) + dot n (fun (i : Int) => word s (k * (n : Int) + i)) (fun (i : Int) => a i j)) % 65536

def adds_as (n : Nat) (a : Int → Int → Int) (st before after : Seq u8) : Prop :=
  ∀ (i k : Int), 0 ≤ i ∧ i < (n : Int) ∧ 0 ≤ k ∧ k < 8 → word after (8 * i + k) = (word before (8 * i + k) + dot n (fun (j : Int) => a i j) (fun (j : Int) => word st (k * (n : Int) + j))) % 65536

def tiles_below (n : Nat) (a : Int → Int → Int) (s out : Seq u8) (first : Int) : Prop :=
  ∀ (k j : Int), 0 ≤ k ∧ k < 8 ∧ 0 ≤ j ∧ j < first → word out (place true n k j) = dot n (fun (i : Int) => word s (k * (n : Int) + i)) (fun (i : Int) => a i j) % 65536

def has_taken (start : Seq u64) (r : Nat) (input : Seq u8) (len : Int) (y : Seq u64) : Prop :=
  0 ≤ len ∧ len ≤ (Seq.len input : Int) ∧ mod len (r : Int) = 0 ∧ y = absorb_blocks start (Seq.take input len) r

def rows_below (n : Nat) (a : Int → Int → Int) (st e out : Seq u8) (first : Int) : Prop :=
  ∀ (i k : Int), 0 ≤ i ∧ i < first ∧ 0 ≤ k ∧ k < 8 → word out (8 * i + k) = (word e (8 * i + k) + dot n (fun (j : Int) => a i j) (fun (j : Int) => word st (k * (n : Int) + j))) % 65536

def packed_bit (o : Seq u8) (t : Int) : Int :=
  bit ((Seq.index o (t / 8)).toNat : Int) (7 - t % 8)

def field (d : Nat) (o : Seq u8) (e : Int) : Int :=
  sum d (fun (k : Int) => packed_bit o (e * (d : Int) + k) * (pow2 (asNat ((d : Int) - 1 - k)) : Int))

def holds_fields (p : Params) (words o : Seq u8) (count : Int) : Prop :=
  ∀ (e : Int), 0 ≤ e ∧ e < count → mod (word words e) (q p) = field p.log_q o e

def packed_below (p : Params) (words pk : Seq u8) (first : Int) : Prop :=
  holds_fields p words (Seq.skip pk 16) (8 * first)

def over_zq (p : Params) (c : Seq (Seq Int)) (n1 n2 : Nat) : Prop :=
  Seq.len c = n1 ∧ (∀ (i : Int), 0 ≤ i ∧ i < (n1 : Int) → Seq.len (Seq.index c i) = n2) ∧ (∀ (i j : Int), 0 ≤ i ∧ i < (n1 : Int) ∧ 0 ≤ j ∧ j < (n2 : Int) → 0 ≤ Seq.index (Seq.index c i) j ∧ Seq.index (Seq.index c i) j < q p)

def binary (g : Int → Int) (n : Nat) : Int :=
  if n = 0 then 0 else 2 * binary g (asNat ((n : Int) - 1)) + g ((n : Int) - 1)
termination_by n
decreasing_by all_goals vdec

def has_given (start : Seq u64) (r : Nat) (len : Int) (x : Seq u64) : Prop :=
  0 ≤ len ∧ mod len (r : Int) = 0 ∧ x = iter_p start (asNat (div len (r : Int)))

def tiles_agree (x y : Seq u8) (from_ to_ : Int) : Prop :=
  ∀ (t : Int), from_ ≤ t ∧ t < to_ → Seq.index x t = Seq.index y t

def sums_below (e product out : Seq u8) (count : Int) : Prop :=
  ∀ (i : Int), 0 ≤ i ∧ i < count → word out i = (word e i + word product i) % 65536

def packed_upto (p : Params) (words message : Seq u8) (offset groups : Int) : Prop :=
  holds_fields p words (Seq.skip message offset) (8 * groups)

def packed_width (p : Params) (groups : Int) : Int :=
  if p.log_q = 15 then 15 * groups else 16 * groups

def within (w d : Int) : Prop :=
  w ≤ d ∨ 65536 - d ≤ w

def all_within (m : Seq u8) (d count : Int) : Prop :=
  ∀ (i : Int), 0 ≤ i ∧ i < count → within (word m i) d

def four (set : ParamSet) : u64 :=
  column set.level 0xc000c000c000c#64 0xa000a000a000a#64 0x6000600060006#64

def outside (x d : u64) : u64 :=
  let low : u64 := x &&& ~~~0x8000800080008000#64
  low + (~~~0x8000800080008000#64 ^^^ d) &&& ~~~x ||| x &&& ~~~(low + d)

def rate (set : ParamSet) : Nat :=
  if (params set).shake_is_128 = true then 168 else 136

def sa_upto (tiled : Bool) (n : Nat) (a : Int → Int → Int) (first : Nat) (s out : Seq u8) : Prop :=
  ∀ (k j : Int), 0 ≤ k ∧ k < 8 ∧ 0 ≤ j ∧ j < (n : Int) → word out (place tiled n k j) = dot first (fun (i : Int) => word s (k * (n : Int) + i)) (fun (i : Int) => a i j) % 65536

def row_state (seed : Seq u8) (i : Int) : Seq u64 :=
  xor_block zero_lanes (pad (row_input seed i) 168 SHAKE_PAD)

def quarter (x : u64) (l : Int) : u64 :=
  x >>> (asU 64 (16 * l)).toNat &&& 0xffff#64

def is_column (r a b c d : u64) (l : Int) : Prop :=
  quarter r 0 = quarter a l ∧ quarter r 1 = quarter b l ∧ quarter r 2 = quarter c l ∧ quarter r 3 = quarter d l

def reversed (x : u64) : u64 :=
  x <<< 56 ||| (x &&& 0xff00#64) <<< 40 ||| (x &&& 0xff0000#64) <<< 24 ||| (x &&& 0xff000000#64) <<< 8 ||| x >>> 8 &&& 0xff000000#64 ||| x >>> 24 &&& 0xff0000#64 ||| x >>> 40 &&& 0xff00#64 ||| x >>> 56

def part15 (r : u64) (l : Int) : u64 :=
  r >>> (asU 64 (45 - 15 * l)).toNat &&& 0x7fff#64

def is_column_upto (row : Seq u8) (d : Nat) (o : Seq u8) (k count : Int) : Prop :=
  ∀ (j : Int), 0 ≤ j ∧ j < count → word row j = field d o (8 * j + k)

def all_reduced (p : Params) (m : Seq u8) : Prop :=
  ∀ (k i : Int), 0 ≤ k ∧ k < 8 ∧ 0 ≤ i ∧ i < (p.n : Int) → word m (k * (p.n : Int) + i) < q p

def message_agree (set : ParamSet) (x y : Seq u8) (i : Int) : Prop :=
  mod (word x i) (q (params set)) = mod (word y i) (q (params set))

def all_agree (set : ParamSet) (x y : Seq u8) (n : Int) : Prop :=
  ∀ (i : Int), 0 ≤ i ∧ i < n → message_agree set x y i

def bit32 (x : u32) (k : Int) : Int :=
  ((x >>> (asU 32 k).toNat &&& 1#32).toNat : Int)

def times_b (set : ParamSet) (x : Int) : Int :=
  column set.level (2 * x) (3 * x) (4 * x)

def in_use (set : ParamSet) : u64 :=
  column set.level 0x7fff7fff7fff7fff#64 0xffffffffffffffff#64 0xffffffffffffffff#64

def message_added (set : ParamSet) (c vt e2 u : Seq u8) (i j : Int) : Prop :=
  word c (8 * i + j) = (word vt (8 * j + i) + word e2 (8 * i + j) + Seq.index (Seq.index (encode (params set) (bits u)) i) j) % 65536

def encrypt (p : Params) (pk u seed_se : Seq u8) : Seq (Seq Int) × Seq (Seq Int) :=
  let t2 : Seq u8 × Seq u8 := cut pk (p.len_a / 8)
  let seed_a : Seq u8 := t2.1
  let b : Seq u8 := t2.2
  let t3 : Seq (Seq Int) × Seq (Seq Int) × Seq (Seq Int) := noise_matrices p seed_se
  let s1 : Seq (Seq Int) := t3.1
  let e1 : Seq (Seq Int) := t3.2.1
  let e2 : Seq (Seq Int) := t3.2.2
  (mat_add p (mat_mul p s1 (generate p seed_a)) e1, mat_add p (mat_add p (mat_mul p s1 (unpack p b p.n p.n_hat)) e2) (encode p (bits u)))

def decrypt (p : Params) (st b1 c : Seq (Seq Int)) : Seq u8 :=
  bytes (decode p (mat_sub p c (mat_mul p b1 (transpose st))))

def public_matrix (p : Params) (seed_se z : Seq u8) : Seq (Seq Int) :=
  let t4 : Seq (Seq Int) × Seq (Seq Int) := key_matrices p seed_se
  let st : Seq (Seq Int) := t4.1
  let e : Seq (Seq Int) := t4.2
  mat_add p (mat_mul p (generate p (shake p z p.len_a)) (transpose st)) e

def times_column (m : Nat) (a : Int → Int → Int) (t : Int → Int) : Int → Int :=
  fun (k : Int) => dot m (fun (l : Int) => a k l) t

def row_times (n : Nat) (s : Int → Int) (a : Int → Int → Int) : Int → Int :=
  fun (l : Int) => dot n s (fun (k : Int) => a k l)

def tiles_added (start x tiles : Seq u8) (n : Nat) (done_ : Int) : Prop :=
  (∀ (k j : Int), 0 ≤ k ∧ k < 8 ∧ 0 ≤ j ∧ j < (n : Int) ∧ k * (n : Int) + j < done_ → word x (k * (n : Int) + j) = (word start (k * (n : Int) + j) + word tiles (place true n k j)) % 65536) ∧ (∀ (i : Int), done_ ≤ i ∧ i < ((8 * n : Nat) : Int) → word x i = word start i)

def noise_len (set : ParamSet) : Int :=
  column set.level ((123 : Int) * 168) ((231 : Int) * 136) ((318 : Int) * 136)

def zero_bytes (len : Nat) : Seq u8 :=
  Seq.new len (fun (_i : Int) => 0#8)

def word_byte (key : Seq u8) (j : Int) : u8 :=
  Seq.index (key_word key (asNat (j / 4))) (j % 4)

def swapped (y x : Seq u8) (i : Int) : Prop :=
  Seq.index y (2 * i) = Seq.index x (2 * i + 1) ∧ Seq.index y (2 * i + 1) = Seq.index x (2 * i)

def work_len_spec (set : ParamSet) : Int :=
  ((16 * (params set).n + 256 : Nat) : Int) + noise_len set

attribute [vdef] swapped work_len_spec word valid_n riding_blocks aes_matrix aes_input cipher round_key add_round_key sub_bytes gf_inv is_inverse product xtimes sum8 term affine affine_bit Verus.bit shift_rows mix_columns mix_column dot lanes le64_at keccak_p keccak_f1600 keccak_round theta theta_d theta_c lane rotl64 rho rho_offset pi pi_source chi iota round_constant rc_bit rc state_byte byte_shift place group xor_block shake_lanes row_input shake128 sponge zero_lanes pad state_bytes stored rows_per_call small two_rounds tile_rows squeeze_lanes keygen cut shake256 gen_aes aes schedule_128 rot_word sub_word rcon xor_word q pow2 matrix gen_shake string16 bit unsigned sample cols rows pack_bytes packed_len c2_len signed drop_last pack_bits dc round ec encaps_with_coins params column table_5 split_coins is_loadable sk_parts pk_len sk_len is_seed_form seed_len seed_form noise_in_margin derive error key_matrices noise_matrices noise in_margin centered ct_len be64_byte be64_at affine_inverse masked_product masked_xtimes masked_term spec_blocks shake_matrix finalized stream stream_byte signed_word shaped row_of column_of is_table entries holds_fields packed_bit over_zq packed_width within four outside rate row_state is_column quarter reversed part15 bit32 times_b in_use message_added public_matrix times_column row_times noise_len zero_bytes
attribute [vd] swapped
attribute [vd] work_len_spec
attribute [vd] word
attribute [vd] riding_blocks
attribute [vd] aes_matrix
attribute [vd] aes_input
attribute [vd] cipher
attribute [vd] round_key
attribute [vd] add_round_key
attribute [vd] sub_bytes
attribute [vd] gf_inv
attribute [vd] product
attribute [vd] xtimes
attribute [vd] sum8
attribute [vd] term
attribute [vd] affine
attribute [vd] affine_bit
attribute [vd] Verus.bit
attribute [vd] shift_rows
attribute [vd] mix_columns
attribute [vd] mix_column
attribute [vd] dot
attribute [vd] lanes
attribute [vd] le64_at
attribute [vd] keccak_p
attribute [vd] keccak_f1600
attribute [vd] keccak_round
attribute [vd] theta
attribute [vd] theta_d
attribute [vd] theta_c
attribute [vd] lane
attribute [vd] rotl64
attribute [vd] rho
attribute [vd] rho_offset
attribute [vd] pi
attribute [vd] pi_source
attribute [vd] chi
attribute [vd] iota
attribute [vd] round_constant
attribute [vd] rc_bit
attribute [vd] state_byte
attribute [vd] byte_shift
attribute [vd] place
attribute [vd] group
attribute [vd] xor_block
attribute [vd] shake_lanes
attribute [vd] row_input
attribute [vd] shake128
attribute [vd] sponge
attribute [vd] zero_lanes
attribute [vd] pad
attribute [vd] state_bytes
attribute [vd] stored
attribute [vd] rows_per_call
attribute [vd] two_rounds
attribute [vd] tile_rows
attribute [vd] squeeze_lanes
attribute [vd] keygen
attribute [vd] cut
attribute [vd] shake256
attribute [vd] gen_aes
attribute [vd] aes
attribute [vd] schedule_128
attribute [vd] rot_word
attribute [vd] sub_word
attribute [vd] rcon
attribute [vd] xor_word
attribute [vd] q
attribute [vd] pow2
attribute [vd] matrix
attribute [vd] gen_shake
attribute [vd] string16
attribute [vd] bit
attribute [vd] unsigned
attribute [vd] sample
attribute [vd] cols
attribute [vd] rows
attribute [vd] pack_bytes
attribute [vd] packed_len
attribute [vd] c2_len
attribute [vd] signed
attribute [vd] drop_last
attribute [vd] pack_bits
attribute [vd] dc
attribute [vd] round
attribute [vd] ec
attribute [vd] encaps_with_coins
attribute [vd] params
attribute [vd] column
attribute [vd] table_5
attribute [vd] split_coins
attribute [vd] sk_parts
attribute [vd] pk_len
attribute [vd] sk_len
attribute [vd] seed_len
attribute [vd] seed_form
attribute [vd] noise_in_margin
attribute [vd] derive
attribute [vd] error
attribute [vd] key_matrices
attribute [vd] noise_matrices
attribute [vd] noise
attribute [vd] centered
attribute [vd] ct_len
attribute [vd] be64_byte
attribute [vd] be64_at
attribute [vd] affine_inverse
attribute [vd] masked_product
attribute [vd] masked_xtimes
attribute [vd] masked_term
attribute [vd] spec_blocks
attribute [vd] shake_matrix
attribute [vd] finalized
attribute [vd] stream
attribute [vd] stream_byte
attribute [vd] signed_word
attribute [vd] shaped
attribute [vd] row_of
attribute [vd] column_of
attribute [vd] is_table
attribute [vd] entries
attribute [vd] holds_fields
attribute [vd] packed_bit
attribute [vd] over_zq
attribute [vd] packed_width
attribute [vd] within
attribute [vd] four
attribute [vd] outside
attribute [vd] rate
attribute [vd] row_state
attribute [vd] is_column
attribute [vd] quarter
attribute [vd] reversed
attribute [vd] part15
attribute [vd] bit32
attribute [vd] times_b
attribute [vd] in_use
attribute [vd] message_added
attribute [vd] public_matrix
attribute [vd] times_column
attribute [vd] row_times
attribute [vd] noise_len
attribute [vd] zero_bytes
attribute [vr] rounds x_pow sum absorb_blocks key_word pow binary entries_invert iter_p squeeze

end FrodoAsm.Verus.Kem
