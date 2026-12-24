import NistP.Protocol.Bytes

/-!
# SHA-384, SHA-512 (FIPS 180-4) and HMAC (FIPS 198-1, RFC 2104)

Executable specifications on whole byte strings, written for reading and for test vectors, not for
speed. `Standards/Fips180Thm` and `Fips198Thm` relate them to the standards; published values are checked below.
This file needs no library beyond Lean's core.
-/
namespace NistP.Hash

/-- The bytes of a string of hexadecimal digits (for test vectors). -/
def hex (s : String) : Bytes :=
  let digit (c : Char) : Nat :=
    if c.toNat ≤ 57 then c.toNat - 48 else if c.toNat ≤ 70 then c.toNat - 55 else c.toNat - 87
  let rec go : List Char → Bytes
    | a :: b :: cs => UInt8.ofNat (16 * digit a + digit b) :: go cs
    | _ => []
  go s.toList

/-- The bytes of an ASCII string (for labels and test vectors). -/
def ascii (s : String) : Bytes := s.toList.map fun c => UInt8.ofNat c.toNat

/-- The first `count` pieces of `size` bytes each. -/
def pieces (size : Nat) : (count : Nat) → Bytes → List Bytes
  | 0, _ => []
  | count + 1, bs => bs.take size :: pieces size count (bs.drop size)

/-- Rotation of a 64-bit word to the right, for `0 < k < 64`. -/
def rotr (x : UInt64) (k : UInt64) : UInt64 := x >>> k ||| x <<< (64 - k)

namespace Sha512

/-- The round constants (FIPS 180-4, 4.2.3). -/
def roundConstants : List UInt64 := [
  0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
  0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
  0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
  0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
  0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
  0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
  0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
  0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
  0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
  0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
  0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
  0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
  0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
  0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
  0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
  0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
  0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
  0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
  0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
  0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817]

/-- The eight working variables, or the hash value. -/
structure State where
  (a b c d e f g h : UInt64)

def bigSigma0 (x : UInt64) : UInt64 := rotr x 28 ^^^ rotr x 34 ^^^ rotr x 39
def bigSigma1 (x : UInt64) : UInt64 := rotr x 14 ^^^ rotr x 18 ^^^ rotr x 41
def smallSigma0 (x : UInt64) : UInt64 := rotr x 1 ^^^ rotr x 8 ^^^ x >>> 7
def smallSigma1 (x : UInt64) : UInt64 := rotr x 19 ^^^ rotr x 61 ^^^ x >>> 6
def ch (x y z : UInt64) : UInt64 := (x &&& y) ^^^ (~~~x &&& z)
def maj (x y z : UInt64) : UInt64 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- One round with the constant `k` and the schedule word `w`. -/
def round (s : State) (k w : UInt64) : State :=
  let t1 := s.h + bigSigma1 s.e + ch s.e s.f s.g + k + w
  let t2 := bigSigma0 s.a + maj s.a s.b s.c
  ⟨t1 + t2, s.a, s.b, s.c, s.d + t1, s.e, s.f, s.g⟩

/-- All rounds; `w` holds the next sixteen words of the message schedule. -/
def rounds (s : State) (w : List UInt64) : List UInt64 → State
  | [] => s
  | k :: ks =>
    let next := smallSigma1 (w.getD 14 0) + w.getD 9 0 + smallSigma0 (w.getD 1 0) + w.getD 0 0
    rounds (round s k (w.getD 0 0)) (w.tail ++ [next]) ks

/-- The compression function on a block of 128 bytes. -/
def compress (s : State) (block : Bytes) : State :=
  let t := rounds s ((pieces 8 16 block).map fun w => UInt64.ofNat (beNat w)) roundConstants
  ⟨s.a + t.a, s.b + t.b, s.c + t.c, s.d + t.d, s.e + t.e, s.f + t.f, s.g + t.g, s.h + t.h⟩

/-- The message, a one bit, zeros, and the length in bits as 16 bytes (FIPS 180-4, 5.1.2). -/
def pad (m : Bytes) : Bytes :=
  m ++ [0x80] ++ zeros ((128 - (m.length + 17) % 128) % 128) ++ beBytes 16 (8 * m.length)

def State.bytes (s : State) : Bytes :=
  [s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h].flatMap fun w => beBytes 8 w.toNat

def hash (iv : State) (m : Bytes) : Bytes :=
  let p := pad m
  ((pieces 128 (p.length / 128) p).foldl compress iv).bytes

def iv512 : State :=
  ⟨0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
   0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179⟩

def iv384 : State :=
  ⟨0xcbbb9d5dc1059ed8, 0x629a292a367cd507, 0x9159015a3070dd17, 0x152fecd8f70e5939,
   0x67332667ffc00b31, 0x8eb44a8768581511, 0xdb0c2e0d64f98fa7, 0x47b5481dbefa4fa4⟩

end Sha512

/-- SHA-512. -/
def sha512 (m : Bytes) : Bytes := Sha512.hash Sha512.iv512 m

/-- SHA-384. -/
def sha384 (m : Bytes) : Bytes := (Sha512.hash Sha512.iv384 m).take 48

/-- HMAC over a hash function with blocks of `block` bytes. -/
def hmac (H : Bytes → Bytes) (block : Nat) (key m : Bytes) : Bytes :=
  let k := if key.length > block then H key else key
  let k := k ++ zeros (block - k.length)
  H (k.map (· ^^^ 0x5c) ++ H (k.map (· ^^^ 0x36) ++ m))

def hmacSha512 : Bytes → Bytes → Bytes := hmac sha512 128
def hmacSha384 : Bytes → Bytes → Bytes := hmac sha384 128

/-! ## Test vectors: the empty message of CAVP, NIST's examples (FIPS 180-2, C and D) and cases 2 and 6 of RFC 4231

One is evaluated by the kernel, the others by the compiler's evaluator. -/

#guard sha512 [] =
  hex "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e"
example : sha512 (ascii "abc") =
    hex "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f" := by
  decide +kernel
#guard sha384 (ascii "abc") =
  hex "cb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed8086072ba1e7cc2358baeca134c825a7"
#guard sha512 (ascii "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu") =
  hex "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909"
#guard sha384 (ascii "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu") =
  hex "09330c33f71147e83d192fc782cd1b4753111b173b3b05d22fa08086e3b0f712fcc7c71a557e2db966c3e9fa91746039"
#guard hmacSha384 (ascii "Jefe") (ascii "what do ya want for nothing?") =
  hex "af45d2e376484031617f78d2b58a6b1b9c7ef464f5a01b47e42ec3736322445e8e2240ca5e69e2c78b3239ecfab21649"
#guard hmacSha512 (List.replicate 131 0xaa) (ascii "Test Using Larger Than Block-Size Key - Hash Key First") =
  hex "80b24263c7c1a3ebb71493c1dd7be8b49b46d1f41b4aeec1121b013783f8f3526b56d037e05f2598bd0fd2215d6a1e5295e64f73f63f0aec8b915a985d786598"

end NistP.Hash
