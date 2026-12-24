import Refine.GlazeJoined.Statement.Relation
/-! # The signed test of shortness (section 7 of specs/glaze-lasting-samples.md)

The table of sizes is read from the crate glaze-joined. No claim is on the chance of a keep, nor on what sigma, bound, ex and power mean over the reals. -/
noncomputable section
namespace Refine.GlazeSamples.Score
open Finset Classical Rust
open Common (Bytes)
open Mldsa (read)
open Glaze (Flow firstKept rounded sq)
open Glaze.Argument (Reads many)
open GlazeJoined (sizes)

/-- A row of G: 391 words, and then for each word past the table further words until one is not. -/
def matrixRow (f : Flow) : Reads (List ℤ) := fun a =>
  let fits (b : Bytes) := if number b / 2 < 2147483548 then some (number b) else none
  let value (w : ℕ) : ℤ := (if w % 2 = 1 then -1 else 1) * ((sizes.take 190).countP (· ≤ w / 2) : ℕ)
  (List.range 391).foldlM (fun (x, j) i => ((fits (read f (a + 4 * i) 4)).elim (firstKept 4 fits f j) fun w => some (w, j)).map
    fun (w, j) => (x ++ [value w], j)) ([], a + 1564)
/-- G by rows, and G x. -/
def matrix (f : Flow) : Option (List ℤ) := (many 59 (matrixRow f) 0).map (·.1.flatten)
def times (G x : List ℤ) : List ℤ := (List.range 59).map fun j => ∑ i ∈ range 391, G[391 * j + i]! * x[i]!
def sigma : ℤ := 3427648
def bound : ℤ := 838744748261826
/-- An entry of the mask y. -/
def maskEntry (f : Flow) : Reads ℤ := fun i => do
  let (x, i) ← Glaze.Normal.standard f i
  Glaze.Normal.round (rounded (Nat.sqrt ((sigma ^ 2 - 256).toNat * 2 ^ 192) * x) 112) f i
/-- 2^-x for x in [0, 1] with 100 bits after the point, at 120 bits: the series of the joined form with no added term. -/
def power (x : ℤ) : ℤ := GlazeJoined.power x - 2 ^ 10
/-- x / (2 sigma^2 ln 2) at 100 bits, and 2^-e for e of 0 or more. -/
def ex (x : ℤ) : ℤ := rounded (x * 2 ^ 14 * 87629727456289083434027389325180) 64
def small (e : ℤ) : ℤ := if e / 2 ^ 100 < 128 then power (e % 2 ^ 100) / 2 ^ (e / 2 ^ 100).toNat else 0
/-- The trial is kept, on the 48 bytes from place i on. -/
def Keeps (z v : List ℤ) (f : Flow) (i : ℕ) : Prop :=
  let B := |∑ j ∈ range 59, z[j]! * v[j]!|; let lg1 := ex (2 * B - sq v) - 16; let lg2 := 2 * (ex (2 * B) + 16); let e := max lg1 0
  let u (k : ℕ) : ℕ := number (read f (i + 16 * k) 16)
  (∀ j : ℕ, j < 128 → (j : ℤ) < e / 2 ^ 100 → ¬ (u 0).testBit j) ∧ (u 1 / 2 ^ 8 : ℕ) < power (e % 2 ^ 100) ∧
  rounded ((u 2 / 2 ^ 8 : ℕ) * rounded ((2 ^ 120 + small lg2) * power (min (max (-lg1) 0) (2 ^ 100))) 120) 120 < 2 ^ 120 ∧
  sq z ≤ bound ∧ ∀ x ∈ z, |x| ≤ 4 * sigma

end Refine.GlazeSamples.Score
