import Proof.Model.Aes
import Proof.Model.Arm.Dot

/-!
# The operations of aarch64 instructions

`FX` and `FQ` name what an instruction computes in a general register and in a vector
register, as a function of an immediate and of two operands (`FX`) or three (`FQ`).
-/

namespace FrodoAsm.Arm

/-! ## Elements moved or rotated

`transpose` is what TRN1 and TRN2 compute, and `unzip` is what UZP1 and UZP2 compute, on
elements of `w` bits. `part` is 0 for the first of each pair and 1 for the second.
-/

/-- Element `j` is element `2 * (j / 2) + part` of `x` for even `j`, and of `y` for odd `j`. -/
def transpose (w part : Nat) (x y : BitVec 128) : BitVec 128 :=
  of_lanes (128 / w) fun j =>
    (bits_at (if j % 2 = 0 then x else y) (w * (2 * (j / 2) + part)) w : BitVec w)

/-- Element `j` is element `2 * j + part` of the word of 256 bits with `y` above `x`. -/
def unzip (w part : Nat) (x y : BitVec 128) : BitVec 128 :=
  of_lanes (128 / w) fun j =>
    (bits_at (glue y x : BitVec 256) (w * (2 * j + part)) w : BitVec w)

/-- RAX1: each element of 64 bits of `x`, xor that of `y` rotated left by one. -/
def rotate_xor (x y : BitVec 128) : BitVec 128 :=
  of_lanes 2 fun j =>
    (bits_at x (64 * j) 64 : BitVec 64) ^^^ (bits_at y (64 * j) 64 : BitVec 64).rotateLeft 1

/-- XAR: the xor of each element of 64 bits of `x` and that of `y`, rotated right by `k`. -/
def xor_rotate (k : Nat) (x y : BitVec 128) : BitVec 128 :=
  of_lanes 2 fun j =>
    ((bits_at x (64 * j) 64 : BitVec 64) ^^^ (bits_at y (64 * j) 64 : BitVec 64)).rotateRight k

theorem bits_at_transpose (w part : Nat) (x y : BitVec 128) (j : Nat) (hj : j < 128 / w) :
    (bits_at (transpose w part x y) (w * j) w : BitVec w) =
      bits_at (if j % 2 = 0 then x else y) (w * (2 * (j / 2) + part)) w :=
  bits_at_of_lanes _ _ (Nat.div_mul_le_self _ _) j hj

theorem bits_at_unzip (w part : Nat) (x y : BitVec 128) (j : Nat) (hj : j < 128 / w) :
    (bits_at (unzip w part x y) (w * j) w : BitVec w) =
      bits_at (glue y x : BitVec 256) (w * (2 * j + part)) w :=
  bits_at_of_lanes _ _ (Nat.div_mul_le_self _ _) j hj

theorem bits_at_rotate_xor (x y : BitVec 128) (j : Nat) (hj : j < 2) :
    (bits_at (rotate_xor x y) (64 * j) 64 : BitVec 64) =
      (bits_at x (64 * j) 64 : BitVec 64) ^^^ (bits_at y (64 * j) 64 : BitVec 64).rotateLeft 1 :=
  bits_at_of_lanes _ _ (by decide) j hj

theorem bits_at_xor_rotate (k : Nat) (x y : BitVec 128) (j : Nat) (hj : j < 2) :
    (bits_at (xor_rotate k x y) (64 * j) 64 : BitVec 64) =
      ((bits_at x (64 * j) 64 : BitVec 64) ^^^ (bits_at y (64 * j) 64 : BitVec 64)).rotateRight k :=
  bits_at_of_lanes _ _ (by decide) j hj

end FrodoAsm.Arm

namespace FrodoAsm.Arm.Term

/-- A value: a word of 64 bits with `q` zero, or one of 128 bits with `x` zero. -/
structure V where
  x : BitVec 64
  q : BitVec 128

/-- The operations that leave a word of 64 bits. -/
inductive FX where
  | eor | bic | ror | add | lsl | half | extr
  deriving DecidableEq

/-- What an operation of 64 bits computes. -/
def FX.eval : FX → Nat → V → V → BitVec 64
  | .eor, k, a, b => a.x ^^^ b.x.rotateRight k
  | .bic, k, a, b => a.x &&& ~~~(b.x.rotateRight k)
  | .ror, k, a, _ => a.x.rotateRight k
  | .add, k, a, b => a.x + b.x <<< k
  | .lsl, k, a, _ => a.x <<< k
  | .half, k, a, _ => bits_at a.q (64 * k) 64
  | .extr, k, a, b => bits_at (glue a.x b.x : BitVec (2 * 64)) (k % 64) 64

/-- The operations that leave a word of 128 bits. -/
inductive FQ where
  | zx | eor | and | aese | aesmc | add16 | sub16
  | trn1b | trn2b | trn1h | trn2h | trn1s | trn2s | trn1d | trn2d
  | mlah | sdot | uzp1b | uzp2b | uzp1h | uzp1s | uzp2s | duph
  | dupxh | dupxd | insd | movi | shl16 | shl32 | shl64 | sri64
  | add64 | bic | bcax | eor3 | rax1 | xar | cmhi16
  deriving DecidableEq

/-- What an operation of 128 bits computes. -/
def FQ.eval : FQ → Nat → V → V → V → BitVec 128
  | .zx, _, a, _, _ => zero_ext a.x
  | .eor, _, a, b, _ => a.q ^^^ b.q
  | .and, _, a, b, _ => a.q &&& b.q
  | .aese, _, a, b, _ => FrodoAsm.aese a.q b.q
  | .aesmc, _, a, _, _ => FrodoAsm.aesmc a.q
  | .add16, _, a, b, _ => both8 ((· + · : BitVec 16 → BitVec 16 → BitVec 16)) a.q b.q
  | .sub16, _, a, b, _ => both8 ((· - · : BitVec 16 → BitVec 16 → BitVec 16)) a.q b.q
  | .trn1b, _, a, b, _ => transpose 8 0 a.q b.q
  | .trn2b, _, a, b, _ => transpose 8 1 a.q b.q
  | .trn1h, _, a, b, _ => transpose 16 0 a.q b.q
  | .trn2h, _, a, b, _ => transpose 16 1 a.q b.q
  | .trn1s, _, a, b, _ => transpose 32 0 a.q b.q
  | .trn2s, _, a, b, _ => transpose 32 1 a.q b.q
  | .trn1d, _, a, b, _ => transpose 64 0 a.q b.q
  | .trn2d, _, a, b, _ => transpose 64 1 a.q b.q
  | .mlah, k, a, b, c =>
    both8 ((· + · : BitVec 16 → BitVec 16 → BitVec 16)) a.q (both8 ((· * · : BitVec 16 → BitVec 16 → BitVec 16)) b.q
      (replicate_to (bits_at c.q (16 * k) 16 : BitVec 16)))
  | .sdot, k, a, b, c =>
    both4 ((· + · : BitVec 32 → BitVec 32 → BitVec 32)) a.q (both4 dot4 b.q
      (replicate_to (bits_at c.q (32 * k) 32 : BitVec 32)))
  | .uzp1b, _, a, b, _ => unzip 8 0 a.q b.q
  | .uzp2b, _, a, b, _ => unzip 8 1 a.q b.q
  | .uzp1h, _, a, b, _ => unzip 16 0 a.q b.q
  | .uzp1s, _, a, b, _ => unzip 32 0 a.q b.q
  | .uzp2s, _, a, b, _ => unzip 32 1 a.q b.q
  | .duph, k, a, _, _ => replicate_to (bits_at a.q (16 * k) 16 : BitVec 16)
  | .dupxh, _, a, _, _ => replicate_to (zero_ext a.x : BitVec 16)
  | .dupxd, _, a, _, _ => replicate_to a.x
  | .insd, k, a, b, _ => put_bits a.q k 64 b.x
  | .movi, _, a, _, _ => glue a.x a.x
  | .shl16, k, a, _, _ => each8 (fun x : BitVec 16 => (x <<< k)) a.q
  | .shl32, k, a, _, _ => each4 (fun x : BitVec 32 => (x <<< k)) a.q
  | .shl64, k, a, _, _ => each2 (fun x : BitVec 64 => (x <<< k)) a.q
  | .sri64, k, a, b, _ => both2 (shift_in (w := 64) k) b.q a.q
  | .add64, _, a, b, _ => both2 ((· + · : BitVec 64 → BitVec 64 → BitVec 64)) a.q b.q
  | .bic, _, a, b, _ => a.q &&& ~~~b.q
  | .bcax, _, a, b, c => a.q ^^^ (b.q &&& ~~~c.q)
  | .eor3, _, a, b, c => a.q ^^^ b.q ^^^ c.q
  | .rax1, _, a, b, _ => rotate_xor a.q b.q
  | .xar, k, a, b, _ => xor_rotate k a.q b.q
  | .cmhi16, _, a, b, _ => both8 (ones_if_above (n := 16)) a.q b.q

end FrodoAsm.Arm.Term
