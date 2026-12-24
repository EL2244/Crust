import Kem.Fips203
import Fips.Lanes
import OnLists.Bits
/-! The parts of ML-KEM on arrays of numbers, the form in which the proofs compute. Kem/Agree proves them equal to those of the standard. -/
namespace Threshold.Kem
open Sig.Encode (simpleBitPack simpleBitUnpack)

/-- Section 4.1: n bytes of the sponge with this rate and suffix. XOF gives 840 bytes (Appendix B asks for at least that). -/
def sha (rate d n : Nat) (M : Bytes) : Bytes := (List.range n).map (Keccak.sponge rate d M)
def H : Bytes → Bytes := sha 136 0x06 32
def G : Bytes → Bytes := sha 72 0x06 64
def J : Bytes → Bytes := sha 136 0x1F 32
def PRF (s : Bytes) (b : Nat) : Bytes := sha 136 0x1F 128 (s ++ [b])
def XOF : Bytes → Bytes := sha 168 0x1F 840

def q : Nat := 3329
abbrev Poly := Array Nat
/-- The 256 values f 0, ..., f 255 modulo q. A difference a - b is written a + (q - 1) b. -/
def poly (f : Nat → Nat) : Poly := Array.ofFn (n := 256) fun j => f j % q
def add (f g : Poly) : Poly := poly fun j => f[j]! + g[j]!
def sub (f g : Poly) : Poly := poly fun j => f[j]! + (q - 1) * g[j]!
/-- Algorithms 5 and 6 at d = 12, and at d < 12 after Compress (4.7) and before Decompress (4.8). -/
def encode (f : Poly) : Bytes := simpleBitPack 12 (f[·]!)
def decode (b : Bytes) : Poly := poly (simpleBitUnpack 12 b)
def compress (d : Nat) (f : Poly) : Bytes := simpleBitPack d fun j => (2 ^ (d + 1) * f[j]! + q) / (2 * q) % 2 ^ d
def decompress (d : Nat) (b : Bytes) : Poly := poly fun j => (2 * q * simpleBitUnpack d b j + 2 ^ d) / 2 ^ (d + 1)
/-- Algorithm 7: the values of 12 bits below q, in order; places that are not filled are 0. -/
def sampleNTT (seed : Bytes) : Poly :=
  poly ((((List.range 560).map (simpleBitUnpack 12 (XOF seed))).filter (· < q)).getD · 0)
/-- Algorithm 8 at η = 2, on PRF(s, b). -/
def noise (s : Bytes) (b : Nat) : Poly := poly fun j =>
  let x := simpleBitUnpack 4 (PRF s b) j
  x % 2 + x / 2 % 2 + (q - 1) * (x / 4 % 2 + x / 8)

def bitRev7 (m : Nat) : Nat := (List.range 7).foldl (fun r i => 2 * r + m / 2 ^ i % 2) 0
def zeta (m : Nat) : Nat := 17 ^ bitRev7 m % q
/-- Algorithms 9 and 10, with one pass of the outer loop for each len. -/
def ntt (w : Poly) : Poly := [128, 64, 32, 16, 8, 4, 2].foldl (init := w) fun w len => poly fun j =>
  let z := zeta (128 / len + j / (2 * len))
  if j % (2 * len) < len then w[j]! + z * w[j + len]! else w[j - len]! + (q - 1) * (z * w[j]!)
def nttInv (w : Poly) : Poly :=
  let w := [2, 4, 8, 16, 32, 64, 128].foldl (init := w) fun w len => poly fun j =>
    let z := zeta (256 / len - 1 - j / (2 * len))
    if j % (2 * len) < len then w[j]! + w[j + len]! else z * (w[j]! + (q - 1) * w[j - len]!)
  poly fun j => 3303 * w[j]!
/-- Algorithms 11 and 12. -/
def mul (f g : Poly) : Poly := poly fun j =>
  if j % 2 = 0 then f[j]! * g[j]! + f[j + 1]! * g[j + 1]! * 17 ^ (2 * bitRev7 (j / 2) + 1)
  else f[j - 1]! * g[j]! + f[j]! * g[j - 1]!
def matrix (ρ : Bytes) (i j : Nat) : Poly := sampleNTT (ρ ++ [j, i])
end Threshold.Kem
