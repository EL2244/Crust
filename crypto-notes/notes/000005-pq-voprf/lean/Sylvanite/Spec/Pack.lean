import Mathlib.Data.Nat.Digits.Defs
/-!
Lossy compression modulo `q` and bit packing, on natural numbers.
-/
namespace Sylvanite

/-- `round(2^d x / q) mod 2^d`, halves up. -/
def compress (q d x : ℕ) : ℕ := (2 ^ (d + 1) * x + q) / (2 * q) % 2 ^ d

/-- `round(q y / 2^d)`, halves up. -/
def decompress (q d y : ℕ) : ℕ := (2 * q * y + 2 ^ d) / 2 ^ (d + 1)

/-- The low `n` digits of `x` in base `b`, least significant first. -/
def digitsN (b n x : ℕ) : List ℕ := (List.range n).map fun i => x / b ^ i % b

/-- The number of 64-bit words that hold `n` values of `bits` bits. -/
def packedWords (bits n : ℕ) : ℕ := (n * bits + 63) / 64

/-- Values of `bits` bits laid end to end, least significant bit first, cut into 64-bit words. -/
def pack (bits : ℕ) (v : List ℕ) : List ℕ :=
  digitsN (2 ^ 64) (packedWords bits v.length) (Nat.ofDigits (2 ^ bits) v)

/-- The inverse of `pack`; refuses a wrong length, a padding bit, or a value not below `bound`. -/
def unpack (bits n bound : ℕ) (w : List ℕ) : Option (List ℕ) :=
  let x := Nat.ofDigits (2 ^ 64) w
  if w.length = packedWords bits n ∧ x < 2 ^ (bits * n) ∧ ∀ y ∈ digitsN (2 ^ bits) n x, y < bound
  then some (digitsN (2 ^ bits) n x) else none

/-- Little-endian bytes of 64-bit words. -/
def wordsToBytes (w : List ℕ) : List ℕ := w.flatMap (digitsN 256 8)

/-- Little-endian 64-bit words of a byte string whose length is a multiple of 8. -/
def bytesToWords (b : List ℕ) : Option (List ℕ) :=
  if b.length % 8 = 0
  then some ((List.range (b.length / 8)).map fun i => Nat.ofDigits 256 ((b.drop (8 * i)).take 8))
  else none

end Sylvanite
