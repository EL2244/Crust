import NistP.Protocol.Sha2

/-!
# SHAKE256 (FIPS 202)

An executable specification on whole byte strings, written for reading and for test vectors, not
for speed. `NistP.Protocol.Standards.Fips202Thm` proves it equal to the text of the standard on bits; nothing is
proved of its security. It is also checked against known values below. This file needs no library beyond Lean's core.
-/
namespace NistP.Hash

namespace Keccak

/-- The state: lane `(x, y)` stands at place `x + 5 y`. -/
abbrev State := List UInt64

/-- Rotation of a 64-bit word to the left, for `k < 64`. -/
def rotl (x : UInt64) (k : UInt64) : UInt64 := if k = 0 then x else x <<< k ||| x >>> (64 - k)

def roundConstants : List UInt64 := [
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
  0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- The offsets of the step rho, by place. -/
def offsets : List UInt64 :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

def lane (a : State) (x y : Nat) : UInt64 := a.getD (x % 5 + 5 * (y % 5)) 0

/-- The state whose lane `(x, y)` is `f x y`. -/
def build (f : Nat → Nat → UInt64) : State := (List.range 25).map fun i => f (i % 5) (i / 5)

def theta (a : State) : State :=
  let c := (List.range 5).map fun x => lane a x 0 ^^^ lane a x 1 ^^^ lane a x 2 ^^^ lane a x 3 ^^^ lane a x 4
  let d := (List.range 5).map fun x => c.getD ((x + 4) % 5) 0 ^^^ rotl (c.getD ((x + 1) % 5) 0) 1
  build fun x y => lane a x y ^^^ d.getD x 0

def rho (a : State) : State := List.zipWith rotl a offsets

def pi (a : State) : State := build fun x y => lane a (x + 3 * y) x

def chi (a : State) : State :=
  build fun x y => lane a x y ^^^ (~~~ lane a (x + 1) y &&& lane a (x + 2) y)

def iota (rc : UInt64) : State → State
  | [] => []
  | w :: ws => (w ^^^ rc) :: ws

/-- Keccak-f[1600]. -/
def permute (a : State) : State :=
  roundConstants.foldl (fun a rc => iota rc (chi (pi (rho (theta a))))) a

/-- The lanes of a block: eight bytes each, least significant first; zero behind the block. -/
def lanes (block : Bytes) : State :=
  (pieces 8 25 block).map fun w => UInt64.ofNat (beNat w.reverse)

def bytes (a : State) : Bytes := a.flatMap fun w => (beBytes 8 w.toNat).reverse

/-- The message, the suffix with the first bit of the padding, zeros, and the last bit. -/
def pad (rate : Nat) (suffix : UInt8) (m : Bytes) : Bytes :=
  let z := rate - 1 - m.length % rate
  if z = 0 then m ++ [suffix ||| 0x80] else m ++ [suffix] ++ zeros (z - 1) ++ [0x80]

def absorb (rate : Nat) (p : Bytes) : State :=
  (pieces rate (p.length / rate) p).foldl
    (fun a block => permute (List.zipWith (· ^^^ ·) a (lanes block))) (List.replicate 25 0)

/-- The first `count` blocks of output. -/
def squeeze (rate : Nat) : (count : Nat) → State → Bytes
  | 0, _ => []
  | count + 1, a => (bytes a).take rate ++ squeeze rate count (permute a)

end Keccak

/-- The first `len` bytes of SHAKE256. -/
def shake256 (m : Bytes) (len : Nat) : Bytes :=
  (Keccak.squeeze 136 ((len + 135) / 136) (Keccak.absorb 136 (Keccak.pad 136 0x1f m))).take len

/-! ## Test vectors: the empty message and 200 bytes `a3` are NIST's examples; 135 bytes have a
padding of one byte

One is evaluated by the kernel, the others by the compiler's evaluator. -/

example : shake256 [] 64 =
    hex "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762fd75dc4ddd8c0f200cb05019d67b592f6fc821c49479ab48640292eacb3b7c4be" := by
  decide +kernel
#guard shake256 (List.replicate 135 0xa3) 32 =
  hex "36acdc8ec09dad14523122174245fb10f297998ec08d524d65c90fe57ac0d006"
#guard shake256 (List.replicate 200 0xa3) 200 =
  hex "cd8a920ed141aa0407a22d59288652e9d9f1a7ee0c1e7c1ca699424da84a904d2d700caae7396ece96604440577da4f3aa22aeb8857f961c4cd8e06f0ae6610b1048a7f64e1074cd629e85ad7566048efc4fb500b486a3309a8f26724c0ed628001a1099422468de726f1061d99eb9e93604d5aa7467d4b1bd6484582a384317d7f47d750b8f5499512bb85a226c4243556e696f6bd072c5aa2d9b69730244b56853d16970ad817e213e470618178001c9fb56c54fefa5fee67d2da524bb3b0b61ef0e9114a92cdb"

end NistP.Hash
