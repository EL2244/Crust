import Refine.Glaze.Statement.Parts.Nonce
import Refine.Glaze.Statement.Parts.Steer
import Glaze.Game.Statement.Fixed
/-! # The tables of the samplers against the functions that they stand for -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Rust glaze Classical Real
open Common (Bytes Fq q)
open Fips204 (R Rq)
open Mldsa (read par)

/-- A series of a table at t / 2^112, as a real number. -/
def series (c : List ℤ) (t : ℤ) : ℝ := Normal.chebyshev c t / 2 ^ 112

/-- **ROUND holds the masses of the discrete Gaussian** of deviation 16, rounded down to 128 bits. -/
def Masses : Prop := ∀ y : ℤ, |y| ≤ 224 → (nats tables.ROUND.val)[y.natAbs]! = ⌊2 ^ 128 * (Common.gauss 16 0 y).toReal⌋₊
/-- **KEEP and LOG2 are near their functions** on [-1, 1], with the roundings of the program: exp(t / 2 - 7 / 16) within
9 / 2^79, and -log2((3 + t) / 4) within 11 / 2^88. These are under the 2^-75.8 and 2^-84.5 of tables.rs. -/
def Series : Prop := ∀ t : ℤ, |t| ≤ 2 ^ 112 →
  |series (ints tables.KEEP.val) t - exp (t / 2 ^ 112 / 2 - 7 / 16)| ≤ 9 / 2 ^ 79 ∧
  |series (ints tables.LOG2.val) t + logb 2 ((3 + t / 2 ^ 112) / 4)| ≤ 11 / 2 ^ 88
/-- **These samplers can end.** A normal value keeps each candidate of at least 2^96. At each centre, the rounder keeps a try
whose first 16 bytes do not name the leftover and whose last 8 bytes are below 2^62. -/
def Ends : Prop := ∀ f i,
  (2 ^ 96 ≤ number (read f i 24) % 2 ^ 191 → ∃ z, Normal.standard f i = some (z, i + 24)) ∧
  ∀ c, Normal.wide (read f i 24) < Normal.mass 448 → number (read f (i + 16) 8) < 2 ^ 62 → ∃ y, Normal.round c f i = some (y, i + 24)

open _root_.Glaze.Game in
/-- **The samplers invert their laws**, within the precisions that the game asks. On a kept word the normal value is within
2^-78 of the exact one, and each radius is within 2^-64. -/
def Sharp : Prop :=
  (∀ f i (x : Word 192), number (read f i 24) = x → x.Kept →
    ∃ z, Normal.standard f i = some (z, i + 24) ∧ |z / 2 ^ 80 - normalAt x| ≤ 2⁻¹ ^ 78) ∧
  ∀ s < 63, ∀ f i (u : Word 128), Normal.wide (read f i 16) = u → |Normal.radius s f i / 2 ^ 64 - radiusAt s u| ≤ 2⁻¹ ^ 64

/-- The 320 blocks of 136 bytes in b. -/
def blocksOf (b : Bytes) : Rime.Strings := fun i => fix 136 (b.drop (136 * i))
/-- **At 5 and 6 polynomials the integer draw is the sampler of Rime's model**, on the blocks of the stream, made again while
it fails. -/
def AsRime : Prop := ∀ (t : Nonce.Rest) f i,
  (Nonce.draw₂ 5 6 t f i).map (fun y => (((fun k => (y.1[k.val / 256]!)[k.val % 256]!, fun k => (y.1[5 + k.val / 256]!)[k.val % 256]!) : Common.Pair), y.2)) =
    firstKept (320 * 136) (fun b => Rime.gaussianSample t.v₁ t.v₂ (blocksOf b)) f i

/-- Witness: at ML-DSA-65 with five signers, Steer gives a pick on some cells, and Combine a signature on five responses. In
the proof the matrix, t, the cells and the responses are zero, so the matrix is not that of the public key. -/
def Picked : Prop := ∃ A t0 pk mu x, ∃ y : List Bytes, y.length = 5 ∧
  ∃ pick ∈ Steering.steer (Steering.keyOf .MlDsa65 A t0 20250 8184) mu x 5, (combine (par .MlDsa65) A pk none pick y).isSome

end Refine.Glaze
