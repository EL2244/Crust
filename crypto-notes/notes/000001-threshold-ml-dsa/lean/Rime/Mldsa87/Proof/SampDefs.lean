import Rime.Model.Sampler
/-! # The layout of the Gaussian sampler at ML-DSA-87

Sample of the specification reads 64 strings, each with 60 lanes: 28 for the first part of a vector and 32 for the
second. This module says which bits of a string each lane reads. Ladders, weights and tables do not depend on the
parameter set, and are those of Rime.Model.Sampler. -/
namespace Rime.Mldsa87.Samp
open Rime.Lemmas.Sampler (Blk bitsNat magOf ladSum half)

/-- The eight bits of lane g that pick an entry of the alias table. -/
def idxOf (X : ℕ → Bool) (g : ℕ) : ℕ := bitsNat X (fun t => 60 * t + g) 8
/-- The 36 high bits that lane g compares with the entry's threshold. -/
def hiOf (X : ℕ → Bool) (g : ℕ) : ℕ := bitsNat X (fun t => 540 + 60 * t + g) 36
/-- The 60 low bits of lane g: the exclusive or of one window in each of three pools that all lanes share. -/
def loOf (X : ℕ → Bool) (g : ℕ) : ℕ :=
  ((List.range 60).map fun t =>
    if xor (xor (X (2700 + t)) (X (2760 + g + t))) (X (2879 + 2 * g + t)) then 2 ^ t else 0).sum
/-- Fair bit r of lane g, where M1 is the number of fair bits of a lane of the first part. -/
def ladBit (X : ℕ → Bool) (M1 g : ℕ) (r : ℕ) : Bool :=
  if g < 28 then X (3057 + 28 * r + g) else X (3057 + 28 * M1 + 32 * r + g - 28)
/-- The value of lane g, and whether its high bits tie with the threshold. -/
def value (X : ℕ → Bool) (b1 b2 : Blk) (g : ℕ) : ℤ × Bool :=
  let B := if g < 28 then b1 else b2
  let idx := idxOf X g
  let hi := hiOf X g
  (2 ^ B.m.length * (magOf B idx hi (loOf X g) : ℤ) * (1 - 2 * (if X (480 + g) then 1 else 0))
      + ladSum B.m (ladBit X b1.m.sum g) - half B.m,
   decide ((hi : ℤ) = Int.fdiv (B.thr.getD idx 0) (2 ^ 60)))
/-- The number of lanes of one string that tie. -/
def ties (X : ℕ → Bool) (b1 b2 : Blk) : ℕ :=
  ((List.range 60).filter fun g => (value X b1 b2 g).2).length
/-- The 3,840 values, where lane g of string i gives value 64 g + i, and a flag that is set if some string has four ties
or more. -/
def sampleVec (X : ℕ → ℕ → Bool) (b1 b2 : Blk) : List ℤ × Bool :=
  ((List.range 3840).map fun k => (value (X (k % 256 % 64)) b1 b2 (4 * (k / 256) + k % 256 / 64)).1,
   (List.range 64).any fun i => decide (4 ≤ ties (X i) b1 b2))
end Rime.Mldsa87.Samp
