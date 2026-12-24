import Graupel.Statement.Plain
/-! # Graupel: the public distributions of the simulated rejection test

The simulator of the rejection test (`Graupel.Statement.Rejection`) draws the opened value `v` from a distribution
`P₀` on the integers modulo `P⁴`, and accepts at a rate `g(v)` that it then tilts. This file defines both. Neither
depends on the key, on `Γ` or on the adversary.

At the zero key the opened value is `v = E + r + E₀` modulo `P⁴`: the noise `E` (two squares and a smoothing sum of
units), the mask `r` of twelve uniform bits, and the constant `E₀ = 7,661,000,000`. Its distribution has an exact
Fourier expansion on the integers modulo `P⁴`. Since the parts are independent, the coefficient at frequency `k` is the
product of the characteristic functions of the two squares, of the smoothing sum and of the mask.

* `P₀` keeps the frequencies `±1` to `±1,770` of that expansion, damps each by a factor between 1/2 and 1, and adds the
  constant term: `P₀(v) = (1 + ζ(v)) / P⁴`.
* `g(v)` is the mass of the value `v` with an accepting mask at the zero key, over `P₀(v)`: the sum over the masks that
  the signers' plan accepts at `v` of `2⁻¹²` times the chance that the noise plus `E₀` is `v` less the mask.

Both are fixed numbers. A reduction that draws from `P₀` and flips coins of rate `g` may take them as a table of `P⁴`
(about `2^38.3`) entries, or compute `P₀` from its 1,770 coefficients and `g` from the distribution of the noise at
4,096 points. This file states no cost for either. The definitions are those of the certificate that the proofs check,
term for term. -/
noncomputable section
namespace Graupel.Rejection
open Classical Finset Common Real

/-! ## The signers' plan of the test -/
/-- The public integers of a rejection test on values modulo `modulus`: the mask of each of the `2 ^ maskBits` masks,
an offset, the rule that accepts a mask at a value, and bounds that the proofs read (the accepted arguments lie in
`[low, high]`, at least `gap` apart, above `floor + gap`). -/
structure TestPlan where
  modulus : ℕ
  maskBits : ℕ
  maskOf : Fin (2 ^ maskBits) → ℕ
  offset : ℕ
  accepts : ℕ → Fin (2 ^ maskBits) → Bool
  low : ℕ
  high : ℕ
  gap : ℕ
  floor : ℕ
/-- The argument of mask `λ` at the value `l`: `(l - m(λ) - offset)` modulo the modulus, in `[0, modulus)`. -/
def TestPlan.arg (T : TestPlan) (l : ℕ) (lam : Fin (2 ^ T.maskBits)) : ℤ :=
  ((l : ℤ) - T.maskOf lam - T.offset) % T.modulus
/-- The sum over the masks that the plan accepts at `l` of the weight `w λ` times `q` at the argument less `s`. -/
def TestPlan.acceptedSum (T : TestPlan) (q : ℤ → ℝ) (w : Fin (2 ^ T.maskBits) → ℝ) (l : ℕ) (s : ℤ) : ℝ :=
  ∑ lam, if T.accepts l lam = true then w lam * q (T.arg l lam - s) else 0
/-- The weight of a uniform mask. -/
def TestPlan.uniformWeight (T : TestPlan) : Fin (2 ^ T.maskBits) → ℝ := fun _ => 1 / 2 ^ T.maskBits
/-- The accepted mass at `l` with a uniform mask and no shift: the chance that the value is `l` and the test accepts,
when `q` is the distribution of the rest of the value. -/
def TestPlan.acceptedMass (T : TestPlan) (q : ℤ → ℝ) (l : ℕ) : ℝ := T.acceptedSum q T.uniformWeight l 0

/-- The mask of `λ`, bit by bit with the most significant bit first, written with shifts. It has the values of
`mask`. -/
def planMask (lam : ℕ) : ℕ :=
  ((List.range 12).map fun i => (lam >>> (11 - i)) % 2 * ((P4 + 2 ^ i) >>> (i + 1))).sum
/-- The first value of range `g`, `⌈P g / 32⌉ P³`. -/
def rangeEdge (g : ℕ) : ℕ := ((g * P + 31) / 32) * P ^ 3
/-- The range of `l`, one of 32, from its leading digit in base `P`. -/
def rangeGroup (l : ℕ) : ℕ := l / P ^ 3 * 32 / P
/-- Whether every value of range `g`, less the masks whose five leading bits are `top` and less `off`, lies in
`[lo, hi]`. -/
def planInside (lo hi off g top : ℕ) : Bool :=
  let low : ℤ := ((rangeEdge g : ℤ) - (planMask (top * 128 + 127) + off)) % P4
  decide (lo ≤ low) && decide (low + (rangeEdge (g + 1) : ℤ) - rangeEdge g + planMask 127 ≤ hi)
/-- Whether the distance `j` between a range and the leading bits of a mask is accepted: every range at that distance
stays inside. -/
def planWindow (lo hi off j : ℕ) : Bool := (List.range 32).all fun top => planInside lo hi off ((top + j) % 32) top
/-- The accept rule: mask `λ` is accepted at `l` if the distance from its five leading bits to the range of `l` is. -/
def planAccepts (lo hi off l lam : ℕ) : Bool := planWindow lo hi off ((rangeGroup l + 32 - lam / 128) % 32)
/-- The plan on values modulo `P⁴`, with twelve mask bits, the gap 85,377,888, and the given bounds and offset. -/
def makePlan (lo hi off floor : ℕ) : TestPlan where
  modulus := P4
  maskBits := 12
  maskOf := fun lam => planMask lam.val
  offset := off
  accepts := fun l lam => planAccepts lo hi off l lam.val
  low := lo
  high := hi
  gap := 85377888
  floor := floor
/-- The signers' plan: offset `E₀ = 7,661,000,000`. At these bounds a mask is accepted exactly when the distance from
its five leading bits to the range of the value lies in `[5, 25]`, as in `window`. -/
def signingPlan : TestPlan := makePlan 36052479040 282000000000 7661000000 2771423214

/-! ## The distribution of the noise -/
/-- The chance that the noise `E` of one attempt, on uniform residues, is `a` modulo `P⁴`. -/
def noiseChance (a : ℤ) : ℝ := (chance (unif (Fin 346 ⊕ Fin 219 → ZP × ZP))
  fun φ => modP4 (noiseOf fun i => step0 (φ i).1 + step1 (φ i).2) = modP4 a).toReal

/-! ## Characteristic functions -/
/-- The mean of `f` over a finite type. -/
def uniformMean {α 𝕜 : Type} [Fintype α] [DivisionRing 𝕜] (f : α → 𝕜) : 𝕜 := (∑ a, f a) / Fintype.card α
/-- `exp (i x)`. -/
def cis (x : ℝ) : ℂ := Complex.exp (Complex.I * x)
/-- The angle `2 π k / P⁴` of frequency `k`. -/
def angleOf (k : ℕ) : ℝ := 2 * π * k / P4
/-- A unit of the noise: `step0` and `step1` of a pair of residues. -/
def unitValue (φ : ZP × ZP) : ℤ := step0 φ.1 + step1 φ.2
/-- The residues of `n` units. -/
abbrev UnitDraws (n : ℕ) := Fin n → ZP × ZP
/-- The sum of `n` units. -/
def unitSum {n : ℕ} (φ : UnitDraws n) : ℤ := ∑ i, unitValue (φ i)
/-- The characteristic function of `A` times the square of a sum of `n` units. -/
def squareTransform (n A : ℕ) (x : ℝ) : ℂ := uniformMean fun φ : UnitDraws n => cis (x * (A * unitSum φ ^ 2))
/-- The characteristic function of the two squares `17365 U₁ ^ 2 + 31483 U₂ ^ 2`, over 223 and 123 units. -/
def coinTransform (x : ℝ) : ℂ := squareTransform 223 17365 x * squareTransform 123 31483 x
/-- The characteristic function of one unit, which is real since a unit is symmetric. -/
def unitTransform (x : ℝ) : ℝ := uniformMean fun φ => cos (x * unitValue φ)
/-- The characteristic function of the smoothing sum: 40 units each of weight 1, 300 and 90,000, and 99 of weight
385,727. -/
def smoothingTransform (x : ℝ) : ℝ :=
  unitTransform x ^ 40 * unitTransform (300 * x) ^ 40 * unitTransform (90000 * x) ^ 40 * unitTransform (385727 * x) ^ 99
/-- The characteristic function of the mask of a uniform `λ`. -/
def maskTransform (x : ℝ) : ℂ := uniformMean fun i : Fin (2 ^ signingPlan.maskBits) => cis (x * signingPlan.maskOf i)
/-- The Fourier coefficient at frequency `k` of the value at the zero key: the product over its parts, times the
offset's phase. -/
def valueTransform (k : ℕ) : ℂ :=
  coinTransform (angleOf k) * smoothingTransform (angleOf k) * maskTransform (angleOf k) *
    cis (angleOf k * signingPlan.offset)

/-! ## The band and its damping -/
/-- A real trigonometric polynomial on the integers modulo `t`: coefficients `coeff k` at the integer frequencies
`freq k`. -/
structure Band (K : ℕ) where
  freq : Fin K → ℤ
  coeff : Fin K → ℂ
/-- The value at `y` of the band with each coefficient multiplied by `damp k`: the real part of
`∑ₖ coeff k · damp k · exp (2 π i freq k y / t)`. -/
def Band.eval {K : ℕ} (t : ℕ) (Z : Band K) (damp : Fin K → ℂ) (y : ℝ) : ℝ :=
  ∑ k, (Z.coeff k * damp k * Complex.exp (Complex.I * (2 * Real.pi * Z.freq k / t * y))).re
/-- The density `(1 + ζ(l)) / t` of a damped band `ζ` on the plan's values. -/
def bandDensity {K : ℕ} (T : TestPlan) (Z : Band K) (damp : Fin K → ℂ) (l : Fin T.modulus) : ℝ :=
  (1 + Z.eval T.modulus damp l) / T.modulus
/-- The distribution with that density on the values modulo `P⁴` of the signers' plan. If the densities did not sum to
1, the uniform distribution would stand in. For the band below, the certificate that the proofs check puts each density
within a factor `1 ± 2⁻³⁵` of `1 / P⁴`, and its frequencies are not multiples of `P⁴`, so the densities sum to 1. -/
def bandDistribution {K : ℕ} (Z : Band K) (damp : Fin K → ℂ) : PMF (Fin P4) :=
  if h : ∑ l : Fin P4, ENNReal.ofReal (bandDensity signingPlan Z damp l) = 1 then .ofFintype _ h else unif _
/-- The low band of the value's distribution: frequencies 1 to 1,770, each with twice the conjugate of the value's
Fourier coefficient, so that the band is the real part of that stretch of the expansion and its mirror. -/
def lowBand : Band 1770 := ⟨fun k => k.val + 1, fun k => 2 * (starRingEnd ℂ) (valueTransform (k.val + 1))⟩
/-- The number of units of the log-ratio in one nat, `L`, about `2 ^ 35.9`; the slope of the tilt is `1 / L`. -/
def natUnits : ℚ := 93954437972059348050 / 1488938569
/-- `L` as a real number. -/
abbrev natScale : ℝ := natUnits
/-- The relative error of the test's weight on the nonce against the exact log-ratio. -/
def tiltFit : ℝ := 40 * (12531020 / 769 * 20480) * (q * 197256 / P4) / natScale - 1
/-- The angle of frequency `k` of a band. -/
def bandAngle {K : ℕ} (Z : Band K) (k : Fin K) : ℝ := 2 * Real.pi * Z.freq k / P4
/-- The largest shift that the test is built for, `0.06115 ρ`, as a multiple of `ρ`. -/
def shiftCap : ℚ := 6115 / 100000
/-- The damping of frequency `k`: halfway between 1 and the Gaussian factor of that frequency at the largest shift,
so a factor between 1/2 and 1. -/
def bandDamping (k : Fin 1770) : ℂ :=
  ((1 + exp (-(bandAngle lowBand k ^ 2 * (natScale ^ 2 * (1 + tiltFit) ^ 2 * shiftCap ^ 2) / 2))) / 2 : ℝ)

/-! ## The simulator's distributions -/
/-- `P₀`: the distribution of the simulated value `v`, the damped low band of the distribution of the value at the zero
key. -/
def valueDistribution : PMF (Fin P4) := bandDistribution lowBand bandDamping
/-- `g`: the rate at which the simulator accepts `v` before its tilt, the accepted mass at `v` over `P₀(v)`. -/
def acceptRate (l : Fin P4) : ℝ :=
  signingPlan.acceptedMass noiseChance l / bandDensity signingPlan lowBand bandDamping l
/-- The simulated value's distribution lies within a factor `1 ± 2⁻³⁵` of uniform. -/
def ValueNearUniform : Prop := ∀ v, ENNReal.ofReal ((1 - 1 / 2 ^ 35) / P4) ≤ valueDistribution v ∧
  valueDistribution v ≤ ENNReal.ofReal ((1 + 1 / 2 ^ 35) / P4)
end Graupel.Rejection
