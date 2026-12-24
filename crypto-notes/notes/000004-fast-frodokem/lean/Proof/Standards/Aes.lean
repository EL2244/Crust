import Proof.Model.Word

/-!
# AES on words

The transformations of FIPS 197 on a block as a `BitVec 128` whose byte `i` is `in[i]`, the form in
which the proofs compute. `Proof/Frodo/Aes.lean` proves that they give the cipher of note 000014.
-/

namespace FrodoAsm.Fips197

/-! ## Bytes as elements of GF(2⁸) (section 4) -/

/-- `XTIMES` (4.5): the product of a byte and `{02}`. -/
def XTIMES (b : BitVec 8) : BitVec 8 :=
  if b.getLsbD 7 then (b <<< 1) ^^^ 0x1b else b <<< 1

/-- The product of `b` and the `i`th power of `{02}`, by `i` applications of `XTIMES` as in
(4.6). -/
def XTIMES_pow (b : BitVec 8) : Nat → BitVec 8
  | 0 => b
  | i + 1 => XTIMES (XTIMES_pow b i)

/-- The sum of the products of `b` and `{02}` to the power `i`, over the bits `i < n` set in `c`. -/
def mul_aux (b c : BitVec 8) : Nat → BitVec 8
  | 0 => 0
  | n + 1 => mul_aux b c n ^^^ (if c.getLsbD n then XTIMES_pow b n else 0)

/-- `b • c` (section 4.2), computed as in (4.7): the sum of the products of `b` and the powers of
`{02}` whose bits are set in `c`. -/
def mul (b c : BitVec 8) : BitVec 8 := mul_aux b c 8

def pow (b : BitVec 8) : Nat → BitVec 8
  | 0 => 1
  | n + 1 => mul (pow b n) b

/-- The multiplicative inverse of a byte other than `{00}` (4.11): `b²⁵⁴`. -/
def inverse (b : BitVec 8) : BitVec 8 := pow b 254

/-! ## The S-box (section 5.1.1) -/

/-- The affine map of (5.3): `b′ᵢ = tᵢ ⊕ t₍ᵢ₊₄₎ ⊕ t₍ᵢ₊₅₎ ⊕ t₍ᵢ₊₆₎ ⊕ t₍ᵢ₊₇₎ ⊕ cᵢ`, the indices
modulo 8 and `c = {63}`. Bit `i` of `BitVec.rotateRight t k` is bit `(i + k) mod 8` of `t`. -/
def affine (t : BitVec 8) : BitVec 8 :=
  t ^^^ BitVec.rotateRight t 4 ^^^ BitVec.rotateRight t 5 ^^^ BitVec.rotateRight t 6 ^^^ BitVec.rotateRight t 7 ^^^ 0x63

/-- `SBOX`: the inverse of the byte, or `{00}` of `{00}` (5.2), then the affine map. -/
def SBOX (b : BitVec 8) : BitVec 8 := affine (if b = 0 then 0 else inverse b)

/-! ## Sequences of bytes and the state (section 3) -/

/-- Byte `i` of a sequence of bytes. -/
def byte {n : Nat} (x : BitVec n) (i : Nat) : BitVec 8 := x.extractLsb' (8 * i) 8

/-- The word `[a 0, a 1, a 2, a 3]` (section 3.5). -/
def word (a : Nat → BitVec 8) : BitVec 32 := a 3 ++ a 2 ++ a 1 ++ a 0

/-- The block of the sixteen bytes `a 0` to `a 15` (3.4). -/
def block (a : Nat → BitVec 8) : BitVec 128 :=
  a 15 ++ (a 14 ++ (a 13 ++ (a 12 ++ (a 11 ++ (a 10 ++ (a 9 ++ (a 8 ++
    (a 7 ++ (a 6 ++ (a 5 ++ (a 4 ++ (a 3 ++ (a 2 ++ (a 1 ++ a 0))))))))))))))

/-- `s[r, c]` of the state that a block is copied to (3.6): byte `r + 4c` of the block. -/
def state (s : BitVec 128) (r c : Nat) : BitVec 8 := byte s (r + 4 * c)

/-- The block that a state is copied to (3.7): its byte `r + 4c` is `s[r, c]`. -/
def of_state (s : Nat → Nat → BitVec 8) : BitVec 128 :=
  block fun i => s (i % 4) (i / 4)

/-! ## The transformations of the cipher (section 5.1) -/

/-- `SUBBYTES`: `SBOX` of each byte of the state. -/
def SUBBYTES (s : BitVec 128) : BitVec 128 :=
  of_state fun r c => SBOX (state s r c)

/-- `SHIFTROWS` (5.5): `s′[r, c] = s[r, (c + r) mod 4]`. -/
def SHIFTROWS (s : BitVec 128) : BitVec 128 :=
  of_state fun r c => state s r ((c + r) % 4)

/-- `MIXCOLUMNS` (5.8), the four bytes of each column. -/
def MIXCOLUMNS (s : BitVec 128) : BitVec 128 :=
  of_state fun r c =>
    let s0 := state s 0 c
    let s1 := state s 1 c
    let s2 := state s 2 c
    let s3 := state s 3 c
    match r with
    | 0 => mul 0x02 s0 ^^^ mul 0x03 s1 ^^^ s2 ^^^ s3
    | 1 => s0 ^^^ mul 0x02 s1 ^^^ mul 0x03 s2 ^^^ s3
    | 2 => s0 ^^^ s1 ^^^ mul 0x02 s2 ^^^ mul 0x03 s3
    | _ => mul 0x03 s0 ^^^ s1 ^^^ s2 ^^^ mul 0x02 s3

/-- `ADDROUNDKEY` (5.9). The round key is the block of its four words. -/
def ADDROUNDKEY (s k : BitVec 128) : BitVec 128 := s ^^^ k

/-! ## The cipher -/

/-- The round key of a round: the block of the words `w[4 * round .. 4 * round + 3]`. A word
past the end of `w` reads as zero. -/
def round_key (w : List (BitVec 32)) (round : Nat) : BitVec 128 :=
  w.getD (4 * round + 3) 0 ++ w.getD (4 * round + 2) 0 ++ w.getD (4 * round + 1) 0 ++
    w.getD (4 * round) 0

/-- The state of `CIPHER` (Algorithm 1) after line 3 and `n` rounds of lines 4 to 9. -/
def CIPHER_rounds (w : List (BitVec 32)) (inp : BitVec 128) : Nat → BitVec 128
  | 0 => ADDROUNDKEY inp (round_key w 0)
  | n + 1 =>
    ADDROUNDKEY (MIXCOLUMNS (SHIFTROWS (SUBBYTES (CIPHER_rounds w inp n)))) (round_key w (n + 1))

/-- `CIPHER(in, Nr, w)` (Algorithm 1), for `Nr` of 1 or more and `w` of `4 * (Nr + 1)`
words. -/
def CIPHER (inp : BitVec 128) (nr : Nat) (w : List (BitVec 32)) : BitVec 128 :=
  ADDROUNDKEY (SHIFTROWS (SUBBYTES (CIPHER_rounds w inp (nr - 1)))) (round_key w nr)

end FrodoAsm.Fips197

namespace FrodoAsm.Frodo

/-- The block of the first sixteen bytes of a list. -/
def block_of (b : List (BitVec 8)) : BitVec 128 := Fips197.block fun i => nth i b

/-- The first `n` words of four bytes of a list. -/
def words_of (b : List (BitVec 8)) (n : Nat) : List (BitVec 32) :=
  (List.range n).map fun i => Fips197.word fun k => nth (4 * i + k) b

/-- The state after two rounds on `b`, before the key of the second round is added. -/
def two_rounds128 (rk b : List (BitVec 8)) : BitVec 128 :=
  Fips197.MIXCOLUMNS (Fips197.SHIFTROWS (Fips197.SUBBYTES
    (Fips197.CIPHER_rounds (words_of rk 44) (block_of b) 1)))

end FrodoAsm.Frodo
