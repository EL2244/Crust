import Ogive.Statement.Rows
import Fips204.Statement.Keccak
/-! # Further lines of the vector files

The crate meets these lines of score.txt and round.txt, so they tie the programs of Statement/Integers and Statement/Grid to it at single inputs. No line
reads First, a value of Four outside lane 0, a pad, the shift or the number of a kit. -/
noncomputable section
namespace Ogive
open Common
open Fips204.Keccak (shake256)

/-- The n low bytes of x, the lowest first. -/
def bytesOf (n x : ℕ) : Bytes := (List.range n).map fun i => .ofNat 256 (x / 256 ^ i)
/-- The vectors that the lines "count" and "shifted" read, and the challenge of the lines "shifted". -/
def testVector (a one two : ℤ) : Pair :=
  (fun p => (a * p * p + p) % one - one / 2, fun p => (a * (1280 + p) * (1280 + p) + (1280 + p)) % two - two / 2)
def testChallenge : Rime.Challenge := fun p => if p.val % 5 = 0 ∧ p.val < 245 then (-1) ^ (p.val / 5) else 0
/-- The line "noise 1": Noise on the outputs of SHAKE256 for the strings "noise 1" and "dither". -/
def NoiseVector : Prop := noise (fun x i => shake256 [110, 111, 105, 115, 101, 32, 49] (8 * x + i)) (fun i => shake256 [100, 105, 116, 104, 101, 114] i) =
  some (98390079866554199, 383938632176772230, 8968003844623117144)
/-- The output of SHAKE256 for the string "tie", where the first n lanes of each string read the index idx and the high bits hi. -/
def tieWords (n idx hi : ℕ) : PadWords := fun x i =>
  if x.val % 4 < n ∧ x.val < 32 then (if idx.testBit (x / 4) then 255 else 0)
  else if x.val % 4 < n ∧ 36 ≤ x.val ∧ x.val < 180 then (if hi.testBit ((x - 36) / 4) then 255 else 0)
  else shake256 [116, 105, 101] (8 * x + i)
/-- The lines "tie 1 3" and "tie 1 4": the low bits decide at three ties, and four ties fail the draw. -/
def TieVectors : Prop := noise (tieWords 3 9 42323373892) 0 = some (160155346389252513, -191241943098180539, 0) ∧
  noise (tieWords 4 12 65943519343) 0 = none
/-- The line "count 3 8", at the challenge 1, which fixes the role and the sign of each pad value, and the line "shifted 10 10", whose value depends on the
form of the product c X. -/
def CountVectors : Prop := (∀ r ∈ Three.rows[2]?,
    r.ρ.count (350151446889698105, -222616316655075392, 17686443879760925667) (testVector 8 200001 40001) (Pi.single 0 1) (testVector 10 201 151) = 6) ∧
  ∀ r ∈ Three.rows[9]?,
    r.ρ.count (-146536111145255096, -283490182328020699, 517053516146946162) (testVector 10 200001 40001) testChallenge (testVector 10 13 13) = 9
/-- The digest of the running sums of the weights of Round at the centre A, in 14 bytes each. -/
def Grid.digest (γ : Grid) (A : ℕ) : Bytes := List.ofFn fun i : Fin 32 =>
  shake256 ((List.range (2 * γ.h)).flatMap fun j => bytesOf 14 ((γ.weights A).take (j + 1)).sum) i
/-- Lines of round.txt, by the number of the row, the centre and the digest. Together they read each case of Side and the last centre q - 1. -/
def RoundVectors : Prop := ∀ x ∈ [(7, 8380415, 0xf42aa2dc1e5b47b324632e533c54041a8b7e426900b4eb3cd279227a4320fe2f),
    (10, 1, 0xc023140cd59ce397079ddc3a28da0f631d4c516bfb502563f956520612a50af2),
    (15, 8308993, 0x367299e0e3757dfc1e02f37bfd872953df4e005b32328518efbf683442907502),
    (15, 55552, 0x08fbf38c8d0a4092cec5c76b2214f17806acf8babb2c8f80f5453736f0463761),
    (16, 8380416, 0x8d54460d95fe08a37a17a013a670afacd4083dd34a1576a693fdbd91eb877f93)],
  ∃ ρ ∈ rows[x.1 - 1]?, ρ.grid.digest x.2.1 = (bytesOf 32 x.2.2).reverse
end Ogive
