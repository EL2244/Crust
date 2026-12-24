import Common.Dist
import Graupel.Statement.Plain
import Graupel.Statement.Rings
/-! # Graupel: the lock

The lock releases a party's unlock string `uk` only if the coordinator reported the true value `v` and the attempt passed
the rejection test. Each party adds an encoding of `uk` to its share of a mask. The mask is a sum of products `B_j g_j` of
public matrices with five secret vectors. Four of them are multiplied by `δ = v - v'` and the fifth by `1 - b`, so the
mask is zero on a true and accepted attempt. Otherwise it looks random under module-LWE modulo `P`, in the games of
`Graupel.Statement.LockHides` and under the premises that they take as given. This module defines the matrices, the
secrets, the places that carry the strings, the decoder that reads them back (`Graupel.Model.Decodes`), and the
samples of that problem. -/
noncomputable section
namespace Graupel
open Classical Finset Function Common

/-- Party `j` has the evaluation point `j + 1`. -/
abbrev Party := Fin 128

/-! ## Matrices and secrets -/
/-- A row of four polynomials of degree below 256. -/
abbrev LockRow (S : Type) := Fin 4 → Fin 256 → S
/-- A public matrix `B_j` modulo `P`, with one row for each 256 places of the lock. -/
abbrev LockMatrix := Fin 64 → LockRow ZP
instance : Fintype LockMatrix := inferInstance
/-- A secret `g_j`: four polynomials, held as one vector of coefficients. -/
abbrev LockSecret := Vec 4 ℤ
/-- The lock has up to 64 times 256 places. -/
abbrev LockPlace := Fin (64 * 256)
/-- Coefficient `i` of the product of a row and a vector, in the ring modulo `X ^ 256 + 1`. -/
def lockDot {S : Type} [CommRing S] (a : LockRow S) (g : Vec 4 S) (i : Fin 256) : S := ∑ c, ringMul (a c) g c i
/-- Place `x` of the product of a matrix, read on `[-384, 384]`, with four polynomials modulo `Q`. -/
def lockProduct (B : LockMatrix) (v : Vec 4 ZQ) (x : LockPlace) : ZQ :=
  lockDot (fun c i => ((B x.divNat c i).valMinAbs : ZQ)) v x.modNat
/-- A coefficient of a secret is 0 with probability 1/2, and 1 or -1 with probability 1/4 each. -/
def ternary : PMF ℤ := (unif (Bool × Bool)).map fun b => (b.1.toNat : ℤ) - b.2.toNat
/-- The distribution of a secret: ternary on the coefficients 0 to 239 of each polynomial, and 0 on the others. The
specification draws a secret again if its norm is above 27 (its Table 4). This draw does not, and it has such secrets
(`Graupel.Model.SecretNorm`). A norm above 27 means more than 729 nonzero values among 960, which has chance about
`2 ^ -201.9` for one secret and `2 ^ -199.6` for some one of five (computed from the binomial law; not proved here). -/
def lockSecret : PMF LockSecret := each _ fun i => if i.val % 256 < 240 then ternary else pure 0

/-! ## Which matrix an attempt reads -/
/-- Digit `n` of `v` in base `P`. -/
def digitP (n v : ℕ) : ZP := (v / P ^ n : ℕ)
/-- For an attempt and a commitment hash, a matrix is named by an index below 4 with a digit, or it is the fifth one. -/
abbrev LockTag := Option (Fin 4 × ZP)
/-- The name of `B_j` when the coordinator reports `v'`. For `j < 4` it holds digit `3 - j` of `v'`. -/
def lockTag (j : Fin 5) (v' : ℕ) : LockTag := if h : j.val < 4 then some (⟨j, h⟩, digitP (3 - j) v') else none

/-! ## Places and strings -/
/-- The number of places in use for `T` signers. A place carries 4, 3 or 2 bits, and each signer has the places for 256
bits. -/
def lockPlaces (T : ℕ) : ℕ := T * if T ≤ 8 then 64 else if T ≤ 32 then 86 else 128
/-- The encoding of the string `uk` of party `j` in the signer set `S`: each of the party's own places holds the next
bits of `uk`, low bit first, in the top bits of a value modulo `2 ^ 11`. All other places hold 0. -/
def encodeString (S : Finset Party) (j : Party) (uk : Key) (π : LockPlace) : ℕ :=
  let bits := if #S ≤ 8 then 4 else if #S ≤ 32 then 3 else 2
  let own := (255 + bits) / bits
  if π / own = #{i ∈ S | i < j} then
    (∑ b, (uk b).val * 256 ^ b.val) / 2 ^ (bits * (π % own)) % 2 ^ bits * 2 ^ (11 - bits) else 0
/-- The bits that a place carries for `T` signers: 4, 3 or 2, as in `encodeString`. -/
def lockBits (T : ℕ) : ℕ := if T ≤ 8 then 4 else if T ≤ 32 then 3 else 2
/-- The places that each signer owns, enough for 256 bits, as in `encodeString`. -/
def lockOwn (T : ℕ) : ℕ := (255 + lockBits T) / lockBits T
/-- The string of party `j` in the signer set `S`, read from the summed symbols `y`. With `b = lockBits #S`, each of the
party's places gives the digit `⌊((y + 2 ^ (10 - b)) mod 2 ^ 11) / 2 ^ (11 - b)⌋`, which rounds to the nearest multiple of
`2 ^ (11 - b)`. The digits are read low first, and the first 256 bits are kept. -/
def decodeString (S : Finset Party) (j : Party) (y : LockPlace → ZMod (2 ^ 11)) : Key := fun i =>
  let b := lockBits #S
  let start := lockOwn #S * #{k ∈ S | k < j}
  let digit (t : ℕ) : ℕ :=
    if h : start + t < 64 * 256 then (y ⟨start + t, h⟩ + ((2 ^ (10 - b) : ℕ) : ZMod (2 ^ 11))).val / 2 ^ (11 - b) else 0
  .ofNat 256 ((∑ t ∈ range (lockOwn #S), digit t * 2 ^ (b * t)) / 256 ^ i.val % 256)
/-- An element of the ring of rank 15,360 has 60 blocks of 256 coefficients. A secret's 960 values lie on the first 16
coefficients of each block, and value `16 r + i` is coefficient `i` of block `r`. -/
def lockPosition (n : Fin 960) : Fin (60 * 256) := ⟨256 * (n / 16) + n % 16, by omega⟩
/-- Reads these 960 values as four polynomials with 240 coefficients each. -/
def lockColumns {β : Type} [Zero β] (v : Vec 60 β) : Vec 4 β := fun i =>
  if h : i.val % 256 < 240 then v (lockPosition ⟨240 * (i / 256) + i % 256, by omega⟩) else 0

/-! ## Samples of module-LWE with real errors -/
/-- The point `f = r / N` of a grid on `[0, 1)`. -/
def gridPoint {N : ℕ} (r : Fin N) : ℝ := (r.val : ℝ) / N
/-- A real error `f + k` of width 1.5, by its parts: `r` is uniform below `N`, `f = r / N`, and `k` is a discrete Gaussian
integer centred at `-f`. -/
def realError (N : ℕ) [NeZero N] : PMF (Fin N × ℤ) :=
  (unif (Fin N)).bind fun r => (gauss 1.5 (-gridPoint r)).map fun k => (r, k)
/-- A sample `(a, f, b)` for one row of 256 places, where `f = r / N` is held as `r`. -/
abbrev GridSample (N : ℕ) := LockRow ZP × (Fin 256 → Fin N) × (Fin 256 → ZP)
/-- A real sample has `b = a g + k` modulo `P` and shows the fractional parts `f` of the errors. An ideal sample is
uniform. -/
def gridSample (N : ℕ) [NeZero N] (real : Bool) (g : LockSecret) : PMF (GridSample N) :=
  if real then (unif (LockRow ZP)).bind fun a => (each 256 fun _ => realError N).map fun w =>
    (a, fun i => (w i).1, fun i => lockDot a (fun k => (g k : ZP)) i + (w i).2)
  else unif _
/-- The samples of the lock's problem, on the grid `2 ^ -400` of the capped problem `Graupel.lockLwe`. -/
abbrev LockSample := GridSample (2 ^ 400)
/-- Their distribution, real for a given secret or ideal. -/
abbrev lockSample : Bool → LockSecret → PMF LockSample := gridSample (2 ^ 400)
end Graupel
