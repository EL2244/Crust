import Rust.Spec.Seq

/-! Written by tools/verus_to_lean.py from Verus's log of ../code. -/

set_option linter.unusedVariables false

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

inductive Prg where
  | Aes
  | Shake
  deriving DecidableEq

structure Params where
  log_q : Nat
  n : Nat
  n_hat : Nat
  b : Nat
  d : Nat
  len_a : Nat
  len_sec : Nat
  shake_is_128 : Bool
  len_se : Nat
  len_salt : Nat
  t_x : Seq Int
  prg : Prg
  deriving DecidableEq

def cut {T : Type} (x : Seq T) (len : Nat) : Seq T × Seq T :=
  (Seq.take x (len : Int), Seq.skip x (len : Int))

abbrev RATE_256 : usize :=
  136#64

def shake256 (m : Seq u8) (outlen : Nat) : Seq u8 :=
  sponge m RATE_256.toNat SHAKE_PAD outlen

def shake (p : Params) (x : Seq u8) (y : Nat) : Seq u8 :=
  if p.shake_is_128 = true then shake128 x (y / 8) else shake256 x (y / 8)

def rot_word (w : Seq u8) : Seq u8 :=
  Seq.new 4 (fun (j : Int) => Seq.index w ((j + 1) % 4))

def sub_word (w : Seq u8) : Seq u8 :=
  Seq.new 4 (fun (j : Int) => sbox (Seq.index w j))

def x_pow (n : Nat) : u8 :=
  if n = 0 then 1#8 else xtimes (x_pow (asNat ((n : Int) - 1)))
termination_by n
decreasing_by decreases

def rcon (j : Nat) : Seq u8 :=
  Seq.new 4 (fun (t : Int) => if t = 0 then x_pow (asNat ((j : Int) - 1)) else 0#8)

def xor_word (a b : Seq u8) : Seq u8 :=
  Seq.new 4 (fun (j : Int) => Seq.index a j ^^^ Seq.index b j)

def key_word (key : Seq u8) (i : Nat) : Seq u8 :=
  if i < 4 then Seq.subrange key (4 * (i : Int)) (4 * (i : Int) + 4) else
  let prev : Seq u8 := key_word key (asNat ((i : Int) - 1))
  let temp : Seq u8 := if i % 4 = 0 then xor_word (sub_word (rot_word prev)) (rcon (i / 4)) else
      prev
  xor_word (key_word key (asNat ((i : Int) - 4))) temp
termination_by i
decreasing_by decreases

def schedule_128 (key : Seq u8) : Seq u8 :=
  Seq.new 176 (fun (i : Int) => Seq.index (key_word key (asNat (i / 4))) (i % 4))

def aes (key input : Seq u8) : Seq u8 :=
  cipher input 10 (schedule_128 key)

def pow (b : Int) (e : Nat) : Int :=
  if e = 0 then 1 else b * pow b (asNat ((e : Int) - 1))
termination_by e
decreasing_by decreases

def pow2 (e : Nat) : Nat :=
  asNat (pow 2 e)

def q (p : Params) : Int :=
  (pow2 p.log_q : Int)

def matrix (n1 n2 : Nat) (f : Int → Int → Int) : Seq (Seq Int) :=
  Seq.new n1 (fun (i : Int) => Seq.new n2 (fun (j : Int) => f i j))

def gen_aes (p : Params) (seed_a : Seq u8) : Seq (Seq Int) :=
  matrix p.n p.n (fun (i column : Int) =>
    let (j, k) : Int × Int := (column - column % 8, column % 8)
    let c : Seq u8 := aes seed_a (aes_input i j)
    mod (((Seq.index c (2 * k + 1)).toNat : Int) * 256 + ((Seq.index c (2 * k)).toNat : Int)) (q p))

def bit (x k : Int) : Int :=
  div x (pow2 (asNat k) : Int) % 2

def string16 (x : Int) : Seq Int :=
  Seq.new 16 (fun (k : Int) => bit x k)

def bytes (b : Seq Int) : Seq u8 :=
  Seq.new (Seq.len b / 8) (fun (j : Int) => asU 8 (sum 8 (fun (k : Int) => Seq.index b (8 * j + k) *
      (pow2 (asNat k) : Int))))

def bits (o : Seq u8) : Seq Int :=
  Seq.new (8 * Seq.len o) (fun (t : Int) => bit ((Seq.index o (t / 8)).toNat : Int) (t % 8))

def strings16 (b : Seq Int) : Seq (Seq Int) :=
  Seq.new (Seq.len b / 16) (fun (i : Int) => Seq.subrange b (16 * i) (16 * i + 16))

def unsigned (b : Seq Int) : Int :=
  sum (Seq.len b) (fun (k : Int) => Seq.index b k * (pow2 (asNat k) : Int))

def gen_shake (p : Params) (seed_a : Seq u8) : Seq (Seq Int) :=
  matrix p.n p.n (fun (i j : Int) =>
    let b : Seq u8 := Seq.add (bytes (string16 i)) seed_a
    let c : Seq (Seq Int) := strings16 (bits (shake128 b (16 * p.n / 8)))
    mod (unsigned (Seq.index c j)) (q p))

def generate (p : Params) (seed_a : Seq u8) : Seq (Seq Int) :=
  match p.prg with
  | .Aes => gen_aes p seed_a
  | .Shake => gen_shake p seed_a

def sample (p : Params) (r : Seq Int) : Int :=
  let t : Int := sum 15 (fun (k : Int) => Seq.index r (k + 1) * (pow2 (asNat k) : Int))
  let e : Int := sum p.d (fun (i : Int) => if t > Seq.index p.t_x i then 1 else 0)
  if Seq.index r 0 = 0 then e else 0 - e

def sample_matrix (p : Params) (r : Seq (Seq Int)) (n1 n2 : Nat) : Seq (Seq Int) :=
  matrix n1 n2 (fun (i j : Int) => sample p (Seq.index r (i * (n2 : Int) + j)))

def cols (c : Seq (Seq Int)) : Nat :=
  Seq.len (Seq.index c 0)

def rows (c : Seq (Seq Int)) : Nat :=
  Seq.len c

def transpose (c : Seq (Seq Int)) : Seq (Seq Int) :=
  matrix (cols c) (rows c) (fun (i j : Int) => Seq.index (Seq.index c j) i)

def mat_mul (p : Params) (x y : Seq (Seq Int)) : Seq (Seq Int) :=
  matrix (rows x) (cols y) (fun (i j : Int) => mod (sum (cols x) (fun (k : Int) => Seq.index
      (Seq.index x i) k * Seq.index (Seq.index y k) j)) (q p))

def mat_add (p : Params) (x y : Seq (Seq Int)) : Seq (Seq Int) :=
  matrix (rows x) (cols x) (fun (i j : Int) => mod (Seq.index (Seq.index x i) j + Seq.index
      (Seq.index y i) j) (q p))

def pack_bytes (b : Seq Int) : Seq u8 :=
  Seq.new (Seq.len b / 8) (fun (j : Int) => asU 8 (sum 8 (fun (k : Int) => Seq.index b (8 * j + k) *
      (pow2 (asNat (7 - k)) : Int))))

def pack (p : Params) (c : Seq (Seq Int)) (n1 n2 : Nat) : Seq u8 :=
  let b : Seq Int := Seq.new (p.log_q * n1 * n2) (fun (t : Int) =>
      let (entry, k) : Int × Int := (div t (p.log_q : Int), mod t (p.log_q : Int))
      let (i, j) : Int × Int := (div entry (n2 : Int), mod entry (n2 : Int))
      bit (Seq.index (Seq.index c i) j) ((p.log_q : Int) - 1 - k))
  pack_bytes b

def st_to_bytes (p : Params) (st : Seq (Seq Int)) : Seq u8 :=
  bytes (Seq.new (16 * p.n_hat * p.n) (fun (t : Int) => Seq.index (string16 (Seq.index (Seq.index st
      (div (t / 16) (p.n : Int))) (mod (t / 16) (p.n : Int)))) (t % 16)))

def keygen_internal (p : Params) (s seed_se z : Seq u8) : Seq u8 × Seq u8 :=
  let (n, n_hat) : Nat × Nat := (p.n, p.n_hat)
  let m : Int := ((n * n_hat : Nat) : Int)
  let seed_a : Seq u8 := shake p z p.len_a
  let a : Seq (Seq Int) := generate p seed_a
  let r : Seq (Seq Int) := strings16 (bits (shake p (Seq.add (Seq.push (Seq.empty : Seq u8) 0x5f#8)
      seed_se) (32 * n * n_hat)))
  let st : Seq (Seq Int) := sample_matrix p (Seq.subrange r 0 m) n_hat n
  let e : Seq (Seq Int) := sample_matrix p (Seq.subrange r m (2 * m)) n n_hat
  let big_b : Seq (Seq Int) := mat_add p (mat_mul p a (transpose st)) e
  let b : Seq u8 := pack p big_b n n_hat
  let pkh : Seq u8 := shake p (Seq.add seed_a b) p.len_sec
  let pk : Seq u8 := Seq.add seed_a b
  let sk : Seq u8 := Seq.add (Seq.add (Seq.add (Seq.add s seed_a) b) (st_to_bytes p st)) pkh
  (pk, sk)

def keygen (p : Params) (seed : Seq u8) : Seq u8 × Seq u8 :=
  let (s, rest) : Seq u8 × Seq u8 := cut seed (p.len_sec / 8)
  let (seed_se, z) : Seq u8 × Seq u8 := cut rest (p.len_se / 8)
  keygen_internal p s seed_se z

def packed_len (p : Params) : Nat :=
  p.log_q * p.n * p.n_hat / 8

def c2_len (p : Params) : Nat :=
  p.log_q * p.n_hat * p.n_hat / 8

def Seq.last {A : Type} [Inhabited A] (self : Seq A) : A :=
  Seq.index self ((Seq.len self : Int) - 1)

def drop_last {A : Type} (self : Seq A) : Seq A :=
  Seq.subrange self 0 ((Seq.len self : Int) - 1)

def signed (b : Seq Int) : Int :=
  (0 - Seq.last b) * (pow2 (asNat ((Seq.len b : Int) - 1)) : Int) + unsigned (drop_last b)

def st_from_bytes (p : Params) (o : Seq u8) : Seq (Seq Int) :=
  matrix p.n_hat p.n (fun (i j : Int) => signed (Seq.index (strings16 (bits o)) (i * (p.n : Int) +
      j)))

def pack_bits (o : Seq u8) : Seq Int :=
  Seq.new (8 * Seq.len o) (fun (t : Int) => bit ((Seq.index o (t / 8)).toNat : Int) (7 - t % 8))

def unpack (p : Params) (o : Seq u8) (n1 n2 : Nat) : Seq (Seq Int) :=
  let b : Seq Int := pack_bits o
  matrix n1 n2 (fun (i j : Int) => sum p.log_q (fun (k : Int) => Seq.index b ((i * (n2 : Int) + j) *
      (p.log_q : Int) + k) * (pow2 (asNat ((p.log_q : Int) - 1 - k)) : Int)))

def mat_sub (p : Params) (x y : Seq (Seq Int)) : Seq (Seq Int) :=
  matrix (rows x) (cols x) (fun (i j : Int) => mod (Seq.index (Seq.index x i) j - Seq.index
      (Seq.index y i) j) (q p))

def round (a b : Int) : Int :=
  div (2 * a + b) (2 * b)

def dc (p : Params) (c : Int) : Int :=
  mod (round (c * (pow2 p.b : Int)) (q p)) (pow2 p.b : Int)

def decode (p : Params) (c : Seq (Seq Int)) : Seq Int :=
  Seq.new (p.b * (p.n_hat * p.n_hat)) (fun (t : Int) =>
    let (entry, k) : Int × Int := (div t (p.b : Int), mod t (p.b : Int))
    let (i, j) : Int × Int := (div entry (p.n_hat : Int), mod entry (p.n_hat : Int))
    bit (dc p (Seq.index (Seq.index c i) j)) k)

def ec (p : Params) (val : Int) : Int :=
  div (val * q p) (pow2 p.b : Int)

def encode (p : Params) (b : Seq Int) : Seq (Seq Int) :=
  matrix p.n_hat p.n_hat (fun (i j : Int) =>
    let val : Int := sum p.b (fun (k : Int) => Seq.index b ((i * (p.n_hat : Int) + j) * (p.b : Int)
        + k) * (pow2 (asNat k) : Int))
    ec p val)

def decaps (p : Params) (c sk : Seq u8) : Seq u8 :=
  let (n, n_hat) : Nat × Nat := (p.n, p.n_hat)
  let m : Int := ((n * n_hat : Nat) : Int)
  let (c1, rest) : Seq u8 × Seq u8 := cut c (packed_len p)
  let (c2, salt) : Seq u8 × Seq u8 := cut rest (c2_len p)
  let (s, rest) : Seq u8 × Seq u8 := cut sk (p.len_sec / 8)
  let (seed_a, rest) : Seq u8 × Seq u8 := cut rest (p.len_a / 8)
  let (b, rest) : Seq u8 × Seq u8 := cut rest (packed_len p)
  let (st_bytes, pkh) : Seq u8 × Seq u8 := cut rest (2 * n_hat * n)
  let big_s : Seq (Seq Int) := transpose (st_from_bytes p st_bytes)
  let b1 : Seq (Seq Int) := unpack p c1 n_hat n
  let big_c : Seq (Seq Int) := unpack p c2 n_hat n_hat
  let big_m : Seq (Seq Int) := mat_sub p big_c (mat_mul p b1 big_s)
  let u1 : Seq u8 := bytes (decode p big_m)
  let (seed_se1, k1) : Seq u8 × Seq u8 := cut (shake p (Seq.add (Seq.add pkh u1) salt)
      (p.len_se + p.len_sec)) (p.len_se / 8)
  let r : Seq (Seq Int) := strings16 (bits (shake p (Seq.add (Seq.push (Seq.empty : Seq u8) 0x96#8)
      seed_se1) (16 * (2 * n * n_hat + n_hat * n_hat))))
  let s1 : Seq (Seq Int) := sample_matrix p (Seq.subrange r 0 m) n_hat n
  let e1 : Seq (Seq Int) := sample_matrix p (Seq.subrange r m (2 * m)) n_hat n
  let a : Seq (Seq Int) := generate p seed_a
  let b2 : Seq (Seq Int) := mat_add p (mat_mul p s1 a) e1
  let e2 : Seq (Seq Int) := sample_matrix p (Seq.subrange r (2 * m) (2 * m +
      ((n_hat * n_hat : Nat) : Int))) n_hat n_hat
  let big_b : Seq (Seq Int) := unpack p b n n_hat
  let v : Seq (Seq Int) := mat_add p (mat_mul p s1 big_b) e2
  let big_c1 : Seq (Seq Int) := mat_add p v (encode p (bits u1))
  let k_hat : Seq u8 := if b1 = b2 ∧ big_c = big_c1 then k1 else s
  shake p (Seq.add (Seq.add (Seq.add c1 c2) salt) k_hat) p.len_sec

inductive Level where
  | N640
  | N976
  | N1344
  deriving DecidableEq

structure ParamSet where
  level : Level
  prg : Prg
  ephemeral : Bool
  deriving DecidableEq

def column {T : Type} (level : Level) (at_640 at_976 at_1344 : T) : T :=
  match level with
  | .N640 => at_640
  | .N976 => at_976
  | .N1344 => at_1344

def table_5 (level : Level) : Seq Int :=
  column level [4643, 13363, 20579, 25843, 29227, 31145, 32103, 32525, 32689, 32745, 32762, 32766,
      32767] [5638, 15915, 23689, 28571, 31116, 32217, 32613, 32731, 32760, 32766, 32767] [9142,
      23462, 30338, 32361, 32725, 32765, 32767]

def params (set : ParamSet) : Params :=
  let l : Level := set.level
  ({ log_q := column l 15 16 16, n := column l 640 976 1344, n_hat := column l 8 8 8, b := column l
      2 3 4, d := column l 12 10 6, len_a := column l 128 128 128, len_sec := column l 128 192 256,
      shake_is_128 := column l true false false, len_se := if set.ephemeral = true then column l 128
      192 256 else column l 256 384 512, len_salt := if set.ephemeral = true then column l 0 0 0
      else column l 256 384 512, t_x := table_5 l, prg := set.prg } : Params)

def split_coins (set : ParamSet) (coins : Seq u8) : Seq u8 × Seq u8 :=
  let p : Params := params set
  let (u, rest) : Seq u8 × Seq u8 := cut coins (p.len_sec / 8)
  (u, Seq.take rest ((p.len_salt / 8 : Nat) : Int))

def encaps (p : Params) (pk u salt : Seq u8) : Seq u8 × Seq u8 :=
  let (n, n_hat) : Nat × Nat := (p.n, p.n_hat)
  let m : Int := ((n * n_hat : Nat) : Int)
  let (seed_a, b) : Seq u8 × Seq u8 := cut pk (p.len_a / 8)
  let pkh : Seq u8 := shake p pk p.len_sec
  let (seed_se, k) : Seq u8 × Seq u8 := cut (shake p (Seq.add (Seq.add pkh u) salt)
      (p.len_se + p.len_sec)) (p.len_se / 8)
  let r : Seq (Seq Int) := strings16 (bits (shake p (Seq.add (Seq.push (Seq.empty : Seq u8) 0x96#8)
      seed_se) (16 * (2 * n * n_hat + n_hat * n_hat))))
  let s1 : Seq (Seq Int) := sample_matrix p (Seq.subrange r 0 m) n_hat n
  let e1 : Seq (Seq Int) := sample_matrix p (Seq.subrange r m (2 * m)) n_hat n
  let a : Seq (Seq Int) := generate p seed_a
  let b1 : Seq (Seq Int) := mat_add p (mat_mul p s1 a) e1
  let c1 : Seq u8 := pack p b1 n_hat n
  let e2 : Seq (Seq Int) := sample_matrix p (Seq.subrange r (2 * m) (2 * m +
      ((n_hat * n_hat : Nat) : Int))) n_hat n_hat
  let big_b : Seq (Seq Int) := unpack p b n n_hat
  let v : Seq (Seq Int) := mat_add p (mat_mul p s1 big_b) e2
  let big_c : Seq (Seq Int) := mat_add p v (encode p (bits u))
  let c2 : Seq u8 := pack p big_c n_hat n_hat
  let ss : Seq u8 := shake p (Seq.add (Seq.add (Seq.add c1 c2) salt) k) p.len_sec
  (Seq.add (Seq.add c1 c2) salt, ss)

def encaps_with_coins (set : ParamSet) (pk coins : Seq u8) : Seq u8 × Seq u8 :=
  encaps (params set) pk (split_coins set coins).1 (split_coins set coins).2

def pk_len (p : Params) : Nat :=
  p.len_a / 8 + packed_len p

def sk_parts (p : Params) (sk : Seq u8) : Seq u8 × Seq u8 × Seq u8 × Seq u8 :=
  let (s, rest) : Seq u8 × Seq u8 := cut sk (p.len_sec / 8)
  let (pk, rest) : Seq u8 × Seq u8 := cut rest (pk_len p)
  let (st_bytes, pkh) : Seq u8 × Seq u8 := cut rest (2 * p.n_hat * p.n)
  (s, pk, st_bytes, pkh)

def sk_len (p : Params) : Nat :=
  p.len_sec / 8 + pk_len p + 2 * p.n_hat * p.n + p.len_sec / 8

def in_support (p : Params) (c : Seq (Seq Int)) : Prop :=
  ∀ (i j : Int), 0 ≤ i ∧ i < (p.n_hat : Int) ∧ 0 ≤ j ∧ j < (p.n : Int) → 0 - (p.d : Int) ≤ Seq.index
      (Seq.index c i) j ∧ Seq.index (Seq.index c i) j ≤ (p.d : Int)

abbrev is_loadable (p : Params) (bytes : Seq u8) : Prop :=
  let (_, pk, st, pkh) : Seq u8 × Seq u8 × Seq u8 × Seq u8 := sk_parts p bytes
  Seq.len bytes = sk_len p ∧ in_support p (st_from_bytes p st) ∧ pkh = shake p pk p.len_sec

def seed_len (p : Params) : Nat :=
  p.len_sec / 8 + p.len_se / 8 + p.len_a / 8

def seed_form (p : Params) (seed : Seq u8) : Seq u8 :=
  Seq.add seed (shake p (keygen p seed).1 p.len_sec)

abbrev is_seed_form (p : Params) (bytes : Seq u8) : Prop :=
  Seq.len bytes = seed_len p + p.len_sec / 8 ∧ bytes = seed_form p (Seq.take bytes
      (seed_len p : Int))

structure Draw where
  read : Bool
  bytes : Seq u8
  deriving DecidableEq

def accepted (self : Draw) : Prop :=
  self.read = true ∧ Seq.len self.bytes = 112 ∧ (∀ (part : Int), 0 ≤ part ∧ part < 7 → Seq.subrange
      self.bytes (16 * part) (16 * part + 16) ≠ Seq.new 16 (fun (_i : Int) => 0#8))

def derive (p : Params) (pkh u salt : Seq u8) : Seq u8 :=
  shake p (Seq.add (Seq.add pkh u) salt) (p.len_se + p.len_sec)

def key_matrices (p : Params) (seed_se : Seq u8) : Seq (Seq Int) × Seq (Seq Int) :=
  let m : Int := ((p.n * p.n_hat : Nat) : Int)
  let r : Seq (Seq Int) := strings16 (bits (shake p (Seq.add (Seq.push (Seq.empty : Seq u8) 0x5f#8)
      seed_se) (32 * p.n * p.n_hat)))
  (sample_matrix p (Seq.subrange r 0 m) p.n_hat p.n, sample_matrix p (Seq.subrange r m (2 * m)) p.n
      p.n_hat)

def noise (p : Params) (seed_se : Seq u8) : Seq u8 :=
  shake p (Seq.add (Seq.push (Seq.empty : Seq u8) 0x96#8) seed_se) (16 *
      (2 * p.n * p.n_hat + p.n_hat * p.n_hat))

def noise_matrices (p : Params) (seed_se : Seq u8) : Seq (Seq Int) × Seq (Seq Int) × Seq
    (Seq Int) :=
  let m : Int := ((p.n * p.n_hat : Nat) : Int)
  let r : Seq (Seq Int) := strings16 (bits (noise p seed_se))
  (sample_matrix p (Seq.subrange r 0 m) p.n_hat p.n, sample_matrix p (Seq.subrange r m (2 * m))
      p.n_hat p.n, sample_matrix p (Seq.subrange r (2 * m) (2 * m + ((p.n_hat * p.n_hat : Nat) :
      Int))) p.n_hat p.n_hat)

def error (p : Params) (key_seed_se seed_se : Seq u8) (i j : Int) : Int :=
  let (st, e) : Seq (Seq Int) × Seq (Seq Int) := key_matrices p key_seed_se
  let (s1, e1, e2) : Seq (Seq Int) × Seq (Seq Int) × Seq (Seq Int) := noise_matrices p seed_se
  sum p.n (fun (k : Int) => Seq.index (Seq.index s1 i) k * Seq.index (Seq.index e k) j) + Seq.index
      (Seq.index e2 i) j - sum p.n (fun (k : Int) => Seq.index (Seq.index e1 i) k * Seq.index
      (Seq.index st j) k)

abbrev in_margin (p : Params) (x : Int) : Prop :=
  0 - q p ≤ x * (pow2 (p.b + 1) : Int) ∧ x * (pow2 (p.b + 1) : Int) < q p

def noise_in_margin (p : Params) (seed u salt : Seq u8) : Prop :=
  let key_seed_se : Seq u8 := (cut (cut seed (p.len_sec / 8)).2 (p.len_se / 8)).1
  let pk : Seq u8 := (keygen p seed).1
  let seed_se : Seq u8 := (cut (derive p (shake p pk p.len_sec) u salt) (p.len_se / 8)).1
  ∀ (i j : Int), 0 ≤ i ∧ i < 8 ∧ 0 ≤ j ∧ j < 8 → in_margin p (error p key_seed_se seed_se i j)

def centered (p : Params) (x : Int) : Int :=
  mod (x + q p / 2) (q p) - q p / 2

def ct_len (p : Params) : Nat :=
  packed_len p + c2_len p + p.len_salt / 8

/-! ## Lemmas -/

def lemma_seq_empty : Prop :=
  ∀ {A : Type} [Inhabited A],
    Seq.len (Seq.empty : Seq A) = 0

def lemma_seq_push_len : Prop :=
  ∀ {A : Type} [Inhabited A] (s : Seq A) (a : A),
    Seq.len (Seq.push s a) = Seq.len s + 1

def lemma_seq_push_index_same : Prop :=
  ∀ {A : Type} [Inhabited A] (s : Seq A) (a : A) (i : Int),
    i = (Seq.len s : Int) →
    Seq.index (Seq.push s a) i = a

def lemma_seq_push_index_different : Prop :=
  ∀ {A : Type} [Inhabited A] (s : Seq A) (a : A) (i : Int),
    i < (Seq.len s : Int) →
    Seq.index (Seq.push s a) i = Seq.index s i

def lemma_correct_for_seed : Prop :=
  ∀ (set : ParamSet) (seed u salt : Seq u8),
    Seq.len seed = seed_len (params set) →
    Seq.len u = (params set).len_sec / 8 →
    Seq.len salt = (params set).len_salt / 8 →
    noise_in_margin (params set) seed u salt →
    (
    let p : Params := params set
    let (pk, sk) : Seq u8 × Seq u8 := keygen p seed
    let (c, ss) : Seq u8 × Seq u8 := encaps p pk u salt
    decaps p c sk = ss)

def lemma_fails_outside_margin : Prop :=
  ∀ (set : ParamSet) (seed u salt : Seq u8) (i j : Int),
    Seq.len seed = seed_len (params set) →
    Seq.len u = (params set).len_sec / 8 →
    Seq.len salt = (params set).len_salt / 8 →
    0 ≤ i ∧ i < 8 →
    0 ≤ j ∧ j < 8 →
    (
    let p : Params := params set
    let key_seed_se : Seq u8 := (cut (cut seed (p.len_sec / 8)).2 (p.len_se / 8)).1
    let seed_se : Seq u8 := (cut (derive p (shake p (keygen p seed).1 p.len_sec) u salt)
        (p.len_se / 8)).1
    ¬in_margin p (centered p (error p key_seed_se seed_se i j))) →
    (
    let p : Params := params set
    let (pk, sk) : Seq u8 × Seq u8 := keygen p seed
    let c : Seq u8 := (encaps p pk u salt).1
    decaps p c sk = shake p (Seq.add c (Seq.take seed ((p.len_sec / 8 : Nat) : Int))) p.len_sec ∨ (∃
        (u1 : Seq u8), u1 ≠ u ∧ Seq.len u1 = Seq.len u ∧ (encaps p pk u1 salt).1 = c))

def lemma_accepts_only_encapsulations : Prop :=
  ∀ (set : ParamSet) (sk c : Seq u8),
    Seq.len sk = sk_len (params set) →
    (sk_parts (params set) sk).2.2.2 = shake (params set) (sk_parts (params set) sk).2.1
        (params set).len_sec →
    Seq.len c = ct_len (params set) →
    (
    let p : Params := params set
    let (s, pk, _, _) : Seq u8 × Seq u8 × Seq u8 × Seq u8 := sk_parts p sk
    let salt : Seq u8 := Seq.skip c ((packed_len p + c2_len p : Nat) : Int)
    (∃ (u : Seq u8), Seq.len u = p.len_sec / 8 ∧ encaps p pk u salt = (c, decaps p c sk)) ∨ decaps p
        c sk = shake p (Seq.add c s) p.len_sec)

end FrodoAsm.Verus.Kem
