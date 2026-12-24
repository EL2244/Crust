import Moulin.Statement.Field
import Moulin.Statement.Sampler
/-! # From shares modulo `P` to shares modulo `q`, and the rounded commitment

The nonce `x` is shared modulo `P = 2 g q Λ + 1`. Each party multiplies its share by `Λ`, scales it by `q/P`, adds a Gaussian
*dither* and rounds. Multiples of `P` become multiples of `q`, so the results sum modulo `q` to about `x/(2 g)`, with no
interaction. The commitment `w` is opened rounded to 14 bits a coefficient, two coefficients in one value of `F_P`. -/
noncomputable section
namespace Moulin
open Common Finset

/-! ## The lift -/
/-- The integer nearest to `a/P`. No quotient ends in a half, since `P` is odd. -/
def roundDiv (a : ℤ) : ℤ := (2 * a + P) / (2 * P)
/-- A party's value modulo `q`, from its share `x` and its dither `e`, which is in units of `1/P`. -/
def lift (Λ : ℕ) (x : Fp) (e : ℤ) : Fq := roundDiv (q * (Λ * x).val + e)
/-- The rounding error times `P`: the centred residue of `-q Λ x - e` modulo `P`. -/
def residue (Λ : ℕ) (x : Fp) (e : ℤ) : ℤ := (-(q * Λ) * x - e : Fp).valMinAbs
/-- An integer pair read modulo `P`. -/
def modP (x : Pair) : Vec 5 Fp × Vec 6 Fp := (fun k => x.1 k, fun k => x.2 k)
/-- The lift on a vector. -/
def liftVec {n : ℕ} (Λ : ℕ) (x : Vec n Fp) (e : Vec n ℤ) : Vec n Fq := fun k => lift Λ (x k) (e k)
/-- The dithers of one attempt, from the chains `d₁` and `d₂` of the two parts. -/
def dither (d₁ d₂ : ℕ × ℕ) : PMF Pair := do pure (← each _ fun _ => Sampler.wide d₁, ← each _ fun _ => Sampler.wide d₂)

/-! ## The rounded commitment -/
/-- Numbers on `[0, 2^14)`, one for each coefficient of `w`. -/
abbrev Digits := Pad 14
/-- `round(2^14 w/q) mod 2^14`. -/
def phase (w : Vec 6 Fq) : Digits := fun i => ((2 ^ 15 * (w i).val + q) / (2 * q) : ℕ)
/-- Two digits in one value, 21 bits apart, so that 128 of them add with no carry. -/
def pack (v : Digits) (i : Fin 768) : Fp := (v ⟨2 * i, by omega⟩).val + 2 ^ 21 * (v ⟨2 * i + 1, by omega⟩).val
def unpack (W : Fin 768 → Fp) : Digits := fun k =>
  let x := (W ⟨k / 2, by omega⟩).val; (if k.val % 2 = 0 then x else x / 2 ^ 21 : ℕ)
/-- The digits that the parties read, from one party's piece `w`, the packed rest of the opened sum and the public digits. -/
def rounded (w : Vec 6 Fq) (rest : Fin 768 → Fp) (pub : Digits) : Digits := unpack (pack (phase w) + rest) + pub
/-- The high bits `w₁` that the parties hash: the top four bits of each digit, after rounding. -/
def bucket (p : Digits) : Vec 6 (ZMod 16) := fun i => ((p i + 512).val / 1024 : ℕ)

/-! ## The response -/
/-- A share of `z` is sent as numbers on `[0, q)` inside `F_P`. -/
def embed (z : Vec 5 Fq) : Vec 5 Fp := fun k => (z k).val
/-- The coordinator reads the sum on `[0, P)` and reduces it modulo `q`. -/
def reduce (z : Vec 5 Fp) : Vec 5 Fq := fun k => (z k).val
/-- `A z - c t₁ 2^d`, which the verifier recomputes. -/
def recomputed (pk : PK) (c : Fin 256 → ℤ) (z : Vec 5 Fq) : Vec 6 Fq := pk.A.app z - scale c (scaleUp pk.t1)
/-- The coordinator's hints, from public values: the places where the verifier's high bits differ from `w₁`. -/
def hintsFor (pk : PK) (c : Fin 256 → ℤ) (z : Vec 5 Fq) (w₁ : Vec 6 (ZMod 16)) : Vec 6 Bool :=
  fun i => highBits (recomputed pk c z) i ≠ w₁ i
end Moulin
