import Common.Dist
import Common.Tools.Norm
/-! # Graupel: the values in the clear

A *block* is what the homomorphic evaluation encrypts for seven signing attempts. This module defines it in the clear: the
generator's residues, the step maps, the mixing, and each attempt's nonce `x`, noise `E` and mask `r`. It also defines
the signing key with its test, the vector `Γ`, the rejection test, and the public choice of the challenge. The order
and the symbols are those of the specification's sections on parameters, the block in the clear, the test and the offset
pick. Polynomial `j` of a pair `s = (s₁, s₂)` is `s[j]`, for `j < 11`. The file holds definitions and no claims;
`Graupel.Model` checks some of their constants and comments. -/
noncomputable section
namespace Graupel
open Classical Finset Function Common
open scoped ENNReal

/-! ## Sizes, byte strings and polynomials -/
/-- A string of `n` bytes. -/
abbrev ByteString (n : ℕ) := Fin n → Fin 256
/-- A string of 32 bytes: a seed, a PRF key or the string that the lock hides. -/
abbrev Key := ByteString 32
/-- A challenge polynomial `c`, by its 256 coefficients. -/
abbrev Challenge := Fin 256 → ℤ
/-- The plaintext prime `P = 769`. -/
abbrev P : ℕ := 769
/-- The plaintext modulus `P ^ 4`, in which the value `v` is opened. -/
abbrev P4 : ℕ := P ^ 4
/-- The integers modulo `P`. -/
abbrev ZP := ZMod P
/-- The product of two polynomials in `ℤ[X]/(X^256 + 1)`. -/
def polyMul (a b : Fin 256 → ℤ) (k : Fin 256) : ℤ := ∑ e, (if e ≤ k then a (k - e) else -a (k - e)) * b e
/-- The conjugate `a* = a(X⁻¹)`. -/
def polyConj (a : Fin 256 → ℤ) (m : Fin 256) : ℤ := if m = 0 then a 0 else -a (-m)
/-- The sum of `x[j] s[j]*` over the 11 polynomials, with the weight `a` on the first five and `b` on the other six. -/
def correlation (a b : ℤ) (x s : Pair) (k : Fin 256) : ℤ :=
  a * ∑ j, polyMul (part x.1 j) (polyConj (part s.1 j)) k + b * ∑ j, polyMul (part x.2 j) (polyConj (part s.2 j)) k
/-- The sum of `f k` over `0 < k < 128`. -/
def sideSum (f : Fin 256 → ℤ) : ℤ := ∑ k : Fin 256 with 1 ≤ k.val ∧ k.val ≤ 127, f k
/-- The probability of the event `E` under the distribution `p`. -/
def chance {α : Type} (p : PMF α) (E : α → Prop) : ℝ≥0∞ := p.toOuterMeasure {x | E x}

/-! ## The signing key and Γ -/
/-- The key has the distribution of FIPS 204: each coefficient of `s₁` and `s₂` is uniform on `[-4, 4]`. The
specification expands the key from a uniform seed by FIPS 204's KeyGen_internal, which this draw stands for. -/
abbrev keyDistribution : PMF Pair := Stock.key
/-- The key test, on the autocorrelation `a` of the key with the weight `6 ^ 2` on `s₂`:
`49 a₀ + 2 √(1250 ∑ aₖ ^ 2) ≤ 5280 ^ 2`, where `0 < k < 128`. -/
def KeyTest (s : Pair) : Prop :=
  49 * (correlation 1 36 s s 0 : ℝ) + 2 * √(1250 * sideSum (correlation 1 36 s s · ^ 2)) ≤ 5280 ^ 2
/-- The distribution of keys that pass the test. -/
def testedKey : PMF Pair := given Stock.key KeyTest
/-- The probability that a key passes the test. `Graupel.Model.TestRate` says that it is positive, and
`Graupel.Sizes.Rate` that it is 3/4 or more. -/
def keyTestRate : ℝ := (chance Stock.key KeyTest).toReal
/-- The vector `Γ`, which the table encrypts. -/
abbrev Gamma := Fin 128 → ℤ
/-- The factor `γ₀`, about 4.231. -/
def gammaFactor : ℝ :=
  17365 * 223 * 31483 * 123 * P4 ^ 2 / (20480 * (17365 * 223 + 31483 * 123) * (6 * 32876 * q) ^ 2)
/-- The real vector `γ₀ (49 a₀, 2 a₁, .., 2 a₁₂₇)` that `Γ` rounds. -/
def gammaCentre (s : Pair) (k : Fin 128) : ℝ :=
  gammaFactor * ((if k = 0 then 49 else 2) * correlation 1 36 s s (k.castLE (by decide)) : ℤ)
/-- A noisy rounding of `a`: the discrete Gaussian of width 2 at the centre `a`, cut at distance 27. -/
def noisyRound (a : ℝ) : PMF ℤ := given (gauss 2 a) fun z => |z - a| ≤ 27
/-- The distribution of `Γ`: each entry is rounded with its own noise. -/
def roundedGamma (a : Fin 128 → ℝ) : PMF Gamma := each 128 fun k => noisyRound (a k)

/-! ## Step 1: the generator's residues -/
/-- The field of `P ^ 2` elements. The pair `(y₀, y₁)` stands for `y₀ + y₁ √7`. -/
abbrev SlotField := ZP × ZP
/-- The product in that field. -/
def SlotField.times (a b : SlotField) : SlotField := (a.1 * b.1 + 7 * a.2 * b.2, a.1 * b.2 + a.2 * b.1)
/-- Slot `(z, m, a)` has `z < 3`, `m < 20` and `a < 256`. A site is a group of eight slots. The site
`(20 z + m, 16 h + l)` holds the slots with `a = 128 h + l + 16 t` for `t < 8`. -/
abbrev Site := Fin 60 × Fin 32
/-- The seed: three plaintexts `k_b`, read at the row `20 z + m` and the position `a`. -/
abbrev GeneratorSeed := Fin 3 → Fin 60 → Fin 256 → SlotField
instance : Fintype GeneratorSeed := inferInstance
/-- The public values `ν_{i, g, r}[a]` of one block, for `i < 8`, `g < 8` and `r < 48`. -/
abbrev Streams := Fin 8 → Fin 8 → Fin 48 → Fin 256 → SlotField
instance : Fintype Streams := inferInstance
/-- `rot(a, i)`: the position `a` moves by `i` on its cycle of 128 positions. -/
def rotate (a : Fin 256) (i : ℕ) : Fin 256 := ⟨128 * (a / 128) + (a + i) % 128, by omega⟩
/-- The position `a` of slot `t` of a site. -/
def slotPosition (o : Fin 32) (t : Fin 8) : Fin 256 := ⟨128 * (o / 16) + o % 16 + 16 * t, by omega⟩
/-- The residue `φ_i` at row `r` and position `a`: the trace `2 y₀` of an inner product of length 384 between public
values and the seed. -/
def residue (K : GeneratorSeed) (α : Streams) (i : Fin 8) (r : Fin 60) (a : Fin 256) : ZP :=
  2 * (∑ g : Fin 8, ∑ b : Fin 3, ∑ d : Fin 16,
    (α i g ⟨16 * b + d, by omega⟩ (rotate a (16 * g))).times (K b r (rotate a (16 * g + d)))).1
/-- The eight residues of each slot, in four pairs `(φ_{2π}, φ_{2π+1})`. -/
abbrev Residues := Site → Fin 8 → Fin 4 → ZP × ZP
instance : Fintype Residues := inferInstance
/-- The residues of the block with the public values `α`. -/
def residues (K : GeneratorSeed) (α : Streams) : Residues := fun j t π =>
  (residue K α ⟨2 * π, by omega⟩ j.1 (slotPosition j.2 t), residue K α ⟨2 * π + 1, by omega⟩ j.1 (slotPosition j.2 t))

/-! ## Step 2: look-ups and signs -/
/-- For a list of runs (width, value), the value of the run that holds `n ≥ 1`. -/
def runValue : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | r :: l, n => if n ≤ r.1 then r.2 else runValue l (n - r.1)
/-- A step map is odd and is 0 on `[-16, 16]`. From 17 on it takes the values of its runs. -/
def stepMap (rows : List (ℕ × ℕ)) (φ : ZP) : ℤ :=
  if φ.valMinAbs.natAbs ≤ 16 then 0 else φ.valMinAbs.sign * runValue rows (φ.valMinAbs.natAbs - 16)
/-- The first step map. -/
def step0 : ZP → ℤ := stepMap [(36, 14), (28, 7), (26, 4), (27, 7), (38, 10), (17, 16), (35, 22), (26, 24), (26, 26),
  (21, 31), (19, 27), (17, 32), (19, 32), (17, 40), (16, 137)]
/-- The second step map. -/
def step1 : ZP → ℤ := stepMap [(40, 27), (36, 21), (32, 25), (32, 41), (28, 49), (28, 68), (24, 77), (24, 63), (20, 75),
  (20, 99), (20, 112), (16, 134), (16, 137), (16, 202), (16, 140)]
/-- The quarter `h < 4` of a residue, from which its two signs are read. -/
def quarter (φ : ZP) : ℤ := ((φ.valMinAbs.natAbs - 1) / 96 : ℕ)
/-- The maps on a pair of residues: `step0` on `φ₀` to `φ₂`, `step1` on `φ₃` to `φ₅`, and the quarter on `φ₆` and `φ₇`. -/
def stepMaps (π : Fin 4) (φ : ZP × ZP) : ℤ × ℤ :=
  (![step0, step0, step1, quarter] π φ.1, ![step0, step1, step1, quarter] π φ.2)
/-- A block holds the outputs of the maps at all slots. -/
abbrev PlainBlock := Site → Fin 8 → Fin 4 → ℤ × ℤ
/-- The block of a seed and public values. -/
def generate (seed : GeneratorSeed) (α : Streams) : PlainBlock := fun j t π => stepMaps π (residues seed α j t π)
/-- An index `[m, a]` into an array of `20 · 256` integers. -/
abbrev Spot := Fin 20 × Fin 256
/-- The output for `φ_i` at the slot `(z, m, a)`, where `s = [m, a]`. -/
def entry {X : Type} (b : Site → Fin 8 → Fin 4 → X × X) (z : Fin 3) (s : Spot) (i : Fin 8) : X :=
  let v := b (⟨20 * z + s.1, by omega⟩, ⟨16 * (s.2 / 128) + s.2 % 16, by omega⟩) ⟨s.2 % 128 / 16, by omega⟩ ⟨i / 2, by omega⟩
  if i.val % 2 = 0 then v.1 else v.2
/-- The array `W_n = step0(φ_i) + step1(φ_{3+i})` at `z`, for `n = 3 i + z`. -/
def arrayW (b : PlainBlock) (n : Fin 9) (s : Spot) : ℤ :=
  entry b ⟨n % 3, by omega⟩ s ⟨n / 3, by omega⟩ + entry b ⟨n % 3, by omega⟩ s ⟨3 + n / 3, by omega⟩
/-- The array `sign_w`: a product of three signs, each read from the quarter of `φ₆` or `φ₇`. -/
def signs (b : PlainBlock) (w : Fin 4) (s : Spot) : ℤ :=
  ∏ z, let c := entry b z s ⟨6 + w / 2, by omega⟩; if w.val % 2 = 0 then 1 - 2 * (c / 2) else 1 - 2 * (c % 2)

/-! ## Step 3: mixing -/
/-- The four inputs `W_{2w} + W_{2w+1}` of the mixing. -/
def mixInput (b : PlainBlock) (w : Fin 4) (s : Spot) : ℤ := arrayW b ⟨2 * w, by omega⟩ s + arrayW b ⟨2 * w + 1, by omega⟩ s
/-- The index that butterfly stage `k` pairs with `s`. -/
def partner (k : Fin 9) (s : Spot) : Spot :=
  if k.val < 7 then (s.1, rotate s.2 (2 ^ k.val)) else if k.val = 7 then (s.1, s.2 + 128) else (s.1 + 10, s.2)
/-- The row `m` moves by `z` on its cycle of ten rows. -/
def shiftRow (z : Fin 10) (s : Spot) : Spot := (⟨10 * (s.1 / 10) + (s.1 + z) % 10, by omega⟩, s.2)
/-- The first sequence of a complementary pair of length 10. -/
def golay0 : Fin 10 → ℤ := ![1, 1, -1, 1, -1, 1, -1, -1, 1, 1]
/-- The second sequence of the pair. -/
def golay1 : Fin 10 → ℤ := ![1, 1, -1, 1, 1, 1, 1, 1, -1, -1]
/-- Two arrays. -/
abbrev ArrayPair := (Spot → ℤ) × (Spot → ℤ)
/-- The first stage mixes ten rows of two arrays by the complementary pair. -/
def golayStage (t : ArrayPair) : ArrayPair :=
  (fun s => ∑ z, (golay0 z * t.1 (shiftRow z s) + golay1 z * t.2 (shiftRow z s)),
  fun s => ∑ z, (golay0 (-z) * t.2 (shiftRow z s) - golay1 (-z) * t.1 (shiftRow z s)))
/-- Butterfly stage `k`. -/
def butterfly (m : ArrayPair) (k : Fin 9) : ArrayPair :=
  (fun s => m.1 s + m.2 (partner k s), fun s => m.1 s - m.2 (partner k s))
/-- The whole mixing: a matrix of size 20,480 with entries `±1` and orthogonal rows. A tenth butterfly stage joins the
two halves. `Graupel.Model.MixScales` proves that it multiplies the sum of squares by 20,480, which for a square matrix
means orthogonal rows of that squared length; `Graupel.Rejection.Fit.Mixes` states that its entries are `±1`. -/
def mix (t : Fin 4 → Spot → ℤ) : Fin 4 → Spot → ℤ :=
  let m := (List.finRange 9).foldl butterfly (golayStage (t 0, t 1))
  let m' := (List.finRange 9).foldl butterfly (golayStage (t 2, t 3))
  ![m.1 + m'.1, m.2 + m'.2, m.1 - m'.1, m.2 - m'.2]

/-! ## Step 4: the seven attempts -/
/-- The array and the row that hold polynomial `j` of the nonce of attempt `k`. -/
def noncePlace (k : Fin 7) (j : Fin 11) : Fin 4 × Fin 20 :=
  if h : k.val < 6 then (⟨2 * (k / 3) + j % 2, by omega⟩, ⟨6 * (k % 3) + j / 2, by omega⟩)
  else ![(1, 5), (1, 11), (1, 17), (0, 18), (1, 18), (0, 19), (1, 19), (2, 18), (3, 18), (2, 19), (3, 19)] j
/-- Coefficient `a` of `x[j]`: a mixed value times a sign. -/
def nonceCoefficient (b : PlainBlock) (k : Fin 7) (j : Fin 11) (a : Fin 256) : ℤ :=
  mix (mixInput b) (noncePlace k j).1 ((noncePlace k j).2, a) * signs b (noncePlace k j).1 ((noncePlace k j).2, a)
/-- The nonce `x` of attempt `k`. -/
def nonce (b : PlainBlock) (k : Fin 7) : Pair :=
  (fun i => nonceCoefficient b k (i.divNat.castAdd 6) i.modNat, fun i => nonceCoefficient b k (i.divNat.natAdd 5) i.modNat)
/-- A pair of real vectors of the shape of a key. -/
abbrev RealPair := Vec 5 ℝ × Vec 6 ℝ
/-- The scaled nonce `κ x`, with `κ₁ = 197256 q / P ^ 4` on the first part and `κ₂ = 32876 q / P ^ 4` on the second. -/
def scaledNonce (x : Pair) : RealPair := (fun k => q * 197256 / P4 * x.1 k, fun k => q * 32876 / P4 * x.2 k)
/-- The two entries of `sign₃` whose product gives bit `i` of the mask. -/
def maskSpot (k : Fin 7) (i : Fin 12) (second : Bool) : Spot := (![5, 11, 17, 5, 11, 17, 5] k,
  rotate (![31, 63, 95, 127, 159, 10, 42, 74, 106, 138, 170, 202] i) (2 * (k.val / 3) + second.toNat))
/-- The twelve mask bits as one number, with bit 0 as the most significant. -/
def maskBits (b : PlainBlock) (k : Fin 7) : ℕ :=
  ∑ i : Fin 12, ((1 - signs b 3 (maskSpot k i false) * signs b 3 (maskSpot k i true)) / 2).toNat * 2 ^ (11 - i.val)
/-- The mask `r`: bit `i` has the weight `P ^ 4 / 2 ^ (i + 1)`, rounded. -/
def mask (l : ℕ) : ℕ := ∑ i ∈ range 12, l / 2 ^ (11 - i) % 2 * ((P4 + 2 ^ i) / 2 ^ (i + 1))
/-- The entries of `W₈` that the noise reads: 346 for the two squares and 219 for the smoothing term. -/
def noiseSpot (k : Fin 7) : Fin 346 ⊕ Fin 219 → Spot
  | .inl i => (![0, 2, 3, 4, 6, 8, 9] k + ![0, 10] ⟨i / 256, by omega⟩, ⟨i % 256, by omega⟩)
  | .inr i => (![5, 11, 17, 15, 1, 7] ⟨(219 * k + i) / 256, by omega⟩, ⟨(219 * k + i) % 256, by omega⟩)
/-- `17365 U₁ ^ 2 + 31483 U₂ ^ 2 + U₃`. The two squares make a nearly exponential value, and `U₃` smooths it. -/
def noiseOf (u : Fin 346 ⊕ Fin 219 → ℤ) : ℤ :=
  17365 * (∑ i with 123 ≤ i.val, u (.inl i)) ^ 2 + 31483 * (∑ i with i.val < 123, u (.inl i)) ^ 2 +
    ∑ i, (if i.val < 40 then 1 else if i.val < 80 then 300 else if i.val < 120 then 90000 else 385727) * u (.inr i)
/-- The noise `E` of attempt `k`, less the constant `E₀`. -/
def exponentialNoise (b : PlainBlock) (k : Fin 7) : ℤ := noiseOf fun i => arrayW b 8 (noiseSpot k i)

/-! ## The rejection test -/
/-- The vector `e(c) = (1, (c c*)₁, .., (c c*)₁₂₇)`. -/
def autocorrelation (c : Challenge) (k : Fin 128) : ℤ :=
  if k = 0 then 1 else polyMul c (polyConj c) (k.castLE (by decide))
/-- `-40 ⟨c, u⟩ - ⟨e(c), Γ⟩`, where `u` is the correlation of `x` and `s` with the weight 6 on `s₂`. The specification
states that, up to rounding, this is `L θ` for the log-ratio `θ` of Gaussian rejection sampling on `κ x + c s`;
`Graupel.Rejection.Fit.Meets` states what follows for the test. -/
def logRatio (x : Pair) (c : Challenge) (s : Pair) (γ : Gamma) : ℤ :=
  -40 * ∑ i, c i * correlation 1 6 x s i - ∑ i, autocorrelation c i * γ i
/-- An integer modulo `P ^ 4`. -/
def modP4 (x : ℤ) : Fin P4 :=
  ⟨(x % P4).toNat, (Int.toNat_lt (Int.emod_nonneg x (by decide))).2 (Int.emod_lt_of_pos x (by decide))⟩
/-- The range of a value `v'`, one of 32, read from its leading digit in base `P`. -/
def rangeOf (l' : Fin P4) : Fin 32 :=
  ⟨32 * (l' / P ^ 3) / P, by have : l'.val < 769 ^ 4 := l'.2; show 32 * (l'.val / 769 ^ 3) / 769 < 32; omega⟩
/-- The accept bit at the range `g`. The five leading mask bits name a cell, and the bit is 1 if `g` less the cell lies in
`[5, 25]` modulo 32. -/
def window (l : ℕ) (g : Fin 32) : Bool := let j := (g.val + 32 - l / 128) % 32; decide (5 ≤ j ∧ j ≤ 25)
/-- The opened value `v = E + r + L θ` modulo `P ^ 4`, with `E₀ = 7,661,000,000`, and the accept bit `b` at each range. -/
def rejectionTest (b : PlainBlock) (k : Fin 7) (c : Challenge) (s : Pair) (γ : Gamma) : Fin P4 × (Fin 32 → Bool) :=
  (modP4 (exponentialNoise b k + logRatio (nonce b k) c s γ + mask (maskBits b k) + 7661000000), window (maskBits b k))

/-! ## The choice of the challenge -/
/-- Each coefficient rounded to `b` bits: the integer nearest to `2 ^ b w / q`, modulo `2 ^ b`. -/
def roundTo (b : ℕ) (w : Vec 6 Fq) : Pad b := fun i => ((2 ^ (b + 1) * (w i).val + q) / (2 * q) : ℕ)
/-- A vector rounded to 14 bits a coefficient. -/
abbrev Rounded := Pad 14
/-- The rounding in which `w` is opened. -/
abbrev round14 : Vec 6 Fq → Rounded := roundTo 14
/-- Column `j` of `A`. -/
def column (A : Mat) (j : Fin 5) : Vec 6 Fq := fun c => A c.divNat j c.modNat
/-- The opened `w` after offset `k`, which adds `X ^ (k mod 512)` and `X ^ ⌊k / 512⌋` to the first two polynomials of the
nonce. -/
def offsetPoint (A : Mat) (wt : Rounded) (k : Fin 8192) : Rounded :=
  wt + roundTo 14 (rot (k.val : ZMod 512) (column A 0)) + roundTo 14 (rot (k.val / 512 : ℕ) (column A 1))
/-- The margin of the score, in steps of `q / 2 ^ 14`. -/
abbrev scoreMargin : ℕ := 122
/-- The score grows with each coefficient that lies within the margin of a boundary between two values of `w₁`. -/
def score (p : Rounded) : ℤ := ∑ i, max 0 ((scoreMargin : ℤ) - 512 + |(((p i).val + 512) % 1024 : ℕ) - (512 : ℤ)|) ^ 2
/-- The 16 offsets of least score, in rising order of the score and then of `k`. -/
def bestOffset (A : Mat) (wt : Rounded) (j : Fin 16) : Fin 8192 :=
  let f k := score (offsetPoint A wt k)
  ((List.finRange 8192).mergeSort fun k k' => f k < f k' ∨ f k = f k' ∧ k ≤ k').getD j 0
/-- The high bits `w₁` of a rounded vector, as the specification's offset pick computes them from the rounding to 14
bits. This is not HighBits of FIPS 204: near a boundary the two differ (`Graupel.Model.HighBits`). The coordinator
keeps a signature only if FIPS 204's verification accepts it. -/
def roundedHigh (p : Rounded) : Vec 6 (ZMod 16) := fun i => ((p i + 512).val / 1024 : ℕ)
/-- The inputs `μ ‖ w1Encode(w₁)` of `H` at the 16 best offsets. -/
def rankedPoints (A : Mat) (mu : Bytes) (wt : Rounded) (j : Fin 16) : Bytes :=
  mu ++ w1Encode (roundedHigh (offsetPoint A wt (bestOffset A wt j)))
/-- The integer nearest to `2 ^ 24 cos(k π / 256)`. -/
def cosine (k : ℕ) : ℤ := round (2 ^ 24 * Real.cos (Real.pi * k / 256))
/-- `2 ^ 48 |f(ζ)| ^ 2` in fixed point, at the root `ζ = exp((2 j + 1) π i / 256)` of `X ^ 256 + 1`. -/
def squareAtRoot (j : Fin 128) (f : Fin 256 → ℤ) : ℕ :=
  square ![∑ k, f k * cosine (k * (2 * j + 1)), ∑ k, f k * cosine (k * (2 * j + 1) + 384)]
/-- The first filter: the squares of `(c c*)ₖ` over `0 < k < 128` add up to at most 1,250. -/
def SumFilter (c : Challenge) : Prop := sideSum (polyMul c (polyConj c) · ^ 2) ≤ 1250
/-- A good challenge is a value of SampleInBall with 49 nonzero coefficients that passes the three filters: the sum
above, `|(c c*)ₖ| ≤ 12` for `0 < k < 128`, and `|c| ^ 2 ≤ 392` at each root of `X ^ 256 + 1`. -/
def GoodChallenge (c : Challenge) : Prop := (∃ o, c = sampleInBall o) ∧ SumFilter c ∧
  (∀ k, k ≠ 0 → |autocorrelation c k| ≤ 12) ∧ (∀ j, squareAtRoot j c ≤ 392 * 2 ^ 48) ∧ #{k | c k ≠ 0} = 49
/-- The first good challenge among 16. -/
def firstGood (c : Fin 16 → Challenge) : Option (Fin 16) := (List.finRange 16).find? fun j => decide (GoodChallenge (c j))
end Graupel
