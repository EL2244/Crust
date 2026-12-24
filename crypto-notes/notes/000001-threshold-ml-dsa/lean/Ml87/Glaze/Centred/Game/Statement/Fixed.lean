import Ml87.Glaze.Centred.Game.Statement.Draws
import Ml87.Glaze.Centred.JointTest.Statement.Redraw
import Ml87.Glaze.Rime.Mldsa87.Model.Functions
-- A copy of `Glaze.Centred.Game.Statement.Fixed` at the constants of ML-DSA-87.
/-! # Glaze with samplers in fixed point (corollaries 1 and 3)

Sections 2, 6 and 13 of specs/glaze.md with section 3 of specs/glaze-centred.md, and Table 9 with lemma 11 of proofs/glaze.md and lemma N4 of proofs/glaze-centred.md. `Routine.Meets` is the table of precisions, `Priced` its price, and
`programs` the printed programs, which meet it (`ProgramsMeet`). `Statement/Series` adds their series, and `Statement/All` the engine and the seeds of the dealer.

**Model.** A word is a uniform integer, so no term pays for a stream from a seed of 32 bytes. A loop of independent tries is the distribution of
a try given that it is kept, and the number of tries is not shown (proofs/glaze.md prices it under `2⁻⁹⁸` for an attempt). Integers have no bound. The two rows of Table 9 on the
key and on masks are outside, and no claim here gives the rate at which honest parties sign.

**Departures from proofs/glaze.md.**
* That file changes the draws where proofs are ideal. Here they change in the whole protocol, so the power falls on the whole advantage, and the
  price covers the rounded direction and the rounded radius as if they showed. This raises it (`PriceFigures`). The proof moves the real values
  behind the words a little, so that they round as the programs do. It uses that a cell of the direction rarely meets the sphere only near its
  boundary, and that no end of a shell lies near a step of the rounding.
* Errors are taken from the exact values at the drawn words. They are asked at all words of the radius and of the rotation, and no public
  constant is allowed in the score.
* The table allows `n₀` the divergence `2^-81.7` of Table 9 on all rows. Rule (R5) of proofs/glaze-centred.md allows `2^-81.4`.
* The precision of `κ⁻¹` and `φ` in `Series.Sharp` is that of the forward analysis in code/calc/variants/glaze_samplers.py. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory ProbabilityTheory Function Classical JointTest
open Finset hiding image
open scoped Matrix
variable {Γ : Setting} {ρ : Row} {R : Rotation}

/-! ## The table of precisions -/
abbrev Word (n : ℕ) := Fin (2 ^ n)
abbrev Nonce := Fin (15 * 256) → ℤ
/-- A word for a normal value is a sign bit over 191 bits, which are drawn again below `2⁹⁶`. -/
def Word.Kept (x : Word 192) : Prop := 2 ^ 96 ≤ x.val % 2 ^ 191
def normalWord : PMF (Word 192) := given (Common.unif _) Word.Kept
/-- `± Φ⁻¹(1 - (x + 1)/2¹⁹²)`. -/
def normalAt (x : Word 192) : ℝ := (if x.val < 2 ^ 191 then 1 else -1) *
  sInf {z | 1 - (x.val % 2 ^ 191 + 1 : ℕ) / 2 ^ 192 ≤ (gaussianReal 0 1).real (Set.Iic z)}
def normals (z : Fin 257 → Word 192) : Vec 257 := WithLp.toLp 2 fun t => normalAt (z t)
/-- The exact direction at the words. -/
def directionAt (z : Fin 257 → Word 192) : Vec 257 := ‖normals z‖⁻¹ • normals z
/-- `F⁻¹(p_s + u (p_(s+1) - p_s))`, the exact radius at the word `u` in shell `s`. -/
def radiusAt (s : ℕ) (u : Word 128) : ℝ :=
  sInf {r | levelAt s + u.val / 2 ^ 128 * (levelAt (s + 1) - levelAt s) ≤ (chiLaw 257).real (Set.Iic r)}

/-- The free parts of a signer's programs at one row. What it keeps has any form, and each value is read as a real number. -/
structure RowRoutine (ρ : Row) (R : Rotation) where
  (Fixed Latent : Type)
  fix : (Fin 257 → Word 192) → Fixed
  direction : Fixed → Vec 257
  /-- The latent, for the word of the rotation, the shell and the word of the radius. -/
  draw : Fixed → R.Word → ℕ → Word 128 → Latent
  radius : Latent → ℝ
  /-- The distribution of `n₀`, the centres, and the chance to keep a value of the table. -/
  base : PMF Nonce
  centre : Pair → (Fin 128 → ℤ) → Latent → Nonce → Fin (15 * 256) → ℝ
  keep : Pair → (Fin 128 → ℤ) → Latent → Nonce → Fin (15 * 256) → ℤ → ℝ
  /-- The score in nats, and its sum with the dither in units, before the last rounding. -/
  score : (Fin 128 → ℤ) → Latent → Chal → ℝ
  units : (Fin 128 → ℤ) → Latent → Chal → Word 192 → ℝ
/-- Section 6 of the specification. -/
def RowRoutine.draws (P : RowRoutine ρ R) : RowDraws ρ R where
  Fixed := P.Fixed
  Latent := P.Latent
  listed κ := do
    let f := P.fix (← each 257 fun _ => normalWord)
    pure (⟨κ, fun t => round (2 ^ 12 * P.direction f t), ← Common.unif _, ← Common.unif _⟩, f)
  committed A x p w := do
    let g := P.draw p.2 w.word (p.1.shell w) (← Common.unif _)
    let y ← programNonce (images A) P.base (P.centre x p.1.κ g) (P.keep x p.1.κ g)
    pure ((round (2 ^ 10 * P.radius g), g), parts y)
  scored _ κ g c := (fun z => round (P.units κ g c z)) <$> normalWord
/-- The deviations of `Σ₀`. -/
def Row.devs (ρ : Row) (i : Fin (15 * 256)) : ℝ := (ρ.checked 0 0).dev i.divNat
/-- The part of `Σ₀^(-1/2) n` in the range of `Σ₀^(-1/2) X` has a norm of at most 30. -/
def Row.Regular (ρ : Row) (x : Pair) (n : Nonce) : Prop := ∀ v, let t := (ρ.checked x 0).matrix *ᵥ v
  (∑ i, t i * n i / ρ.devs i ^ 2) ^ 2 ≤ 30 ^ 2 * ∑ i, t i ^ 2 / ρ.devs i ^ 2
/-- The words are kept, and their normal vector has a norm of at least 6. -/
def Long (z : Fin 257 → Word 192) : Prop := (∀ t, (z t).Kept) ∧ 6 ≤ ‖normals z‖
/-- `M Σ₀ Mᵀ = Σ₀ - X κ⁻² Xᵀ`, and `M` stretches by at most 6.2. -/
def Row.Fills (ρ : Row) (x : Pair) (κ : Fin 128 → ℤ) (M : Matrix (Fin (15 * 256)) (Fin (15 * 256)) ℝ) : Prop :=
  let K := ρ.checked x κ; let L := (K.party 0).lift
  M * K.cov₀ * Mᵀ = K.cov₀ - L * Lᵀ ∧ ∀ v : Fin (15 * 256) → ℝ, ∑ i, (M *ᵥ v) i ^ 2 ≤ 6.2 ^ 2 * ∑ i, v i ^ 2
/-- **Table 9**, with the bound `e` on the centres. -/
structure RowRoutine.Meets (P : RowRoutine ρ R) (e : ℝ) : Prop where
  direction : ∀ z, Long z → ‖P.direction (P.fix z) - directionAt z‖ ≤ 2⁻¹ ^ 75
  radius : ∀ f ω, ∀ s < 63, ∀ u, |P.radius (P.draw f ω s u) - radiusAt s u| ≤ 2⁻¹ ^ 64
  base : renyi 16384 P.base (gaussVec ρ.devs) ≤ .ofReal (Real.exp (16383 * 2 ^ (-81.7 : ℝ)))
  /-- Coins, centres, score and dither, against the exact latent `g'` at the words. -/
  keyed : ∀ x κ, ρ.Passes x κ → ∃ M, ρ.Fills x κ M ∧ ∀ z ω, ∀ s < 63, ∀ u, Long z →
    let K := ρ.checked x κ; let g := P.draw (P.fix z) ω s u; let g' := radiusAt s u • R.exact ω (directionAt z)
    (∀ n ∈ P.base.support, ρ.Regular x n → (∀ i, JointTest.Keeps (P.centre x κ g n i) (P.keep x κ g n i)) ∧
      ∑ i, (P.centre x κ g n i - ((K.party 0).lift *ᵥ (Party.head g').ofLp + M *ᵥ fun j => (n j : ℝ)) i) ^ 2 ≤ e ^ 2) ∧
    ∀ c, Fit c → |P.score κ g c - (K.party fun k => c k).padded g'| ≤ 2⁻¹ ^ 65 ∧ ∀ v : Word 192, v.Kept → ∃ z',
      |z' - normalAt v| ≤ 2⁻¹ ^ 78 ∧ |P.units κ g c v - (P.score κ g c + 2⁻¹ ^ 14 * z' - 2⁻¹ ^ 29) / unit| ≤ 2⁻¹ ^ 56
/-- Such programs for each number of a row, which keep values of one form. -/
structure Routine (Δ : Dealer ρ) (R : Rotation) where
  (Fixed Latent : Type)
  fix : ℕ → (Fin 257 → Word 192) → Fixed
  direction : ℕ → Fixed → Vec 257
  draw : ℕ → Fixed → R.Word → ℕ → Word 128 → Latent
  radius : ℕ → Latent → ℝ
  base : ℕ → PMF Nonce
  centre : ℕ → Pair → (Fin 128 → ℤ) → Latent → Nonce → Fin (15 * 256) → ℝ
  keep : ℕ → Pair → (Fin 128 → ℤ) → Latent → Nonce → Fin (15 * 256) → ℤ → ℝ
  score : ℕ → (Fin 128 → ℤ) → Latent → Chal → ℝ
  units : ℕ → (Fin 128 → ℤ) → Latent → Chal → Word 192 → ℝ
namespace Routine
variable {Δ : Dealer ρ} (P : Routine Δ R)
abbrev row (t : ℕ) : RowRoutine (Δ.row t) R :=
  ⟨_, _, P.fix t, P.direction t, P.draw t, P.radius t, P.base t, P.centre t, P.keep t, P.score t, P.units t⟩
def draws : Draws Δ R :=
  ⟨P.Fixed, P.Latent, fun t => (P.row t).draws.listed, fun t => (P.row t).draws.committed, fun t => (P.row t).draws.scored⟩
/-- The programs of each row in use meet the table. -/
def Meets (e : ℝ) : Prop := ∀ t, Δ.Uses t → (P.row t).Meets e
end Routine
/-- The price of an attempt. -/
def price (e : ℝ) : ℝ := 1.004 * 64 * (e + 2 ^ (-47.35 : ℝ)) ^ 2 + 2 ^ (-81.53 : ℝ)
/-- **Lemma 11 for one attempt.** -/
def Priced : Prop := ∀ ρ ∈ rows, ∀ R (P : RowRoutine ρ R) e, 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e → P.draws.Near (2⁻¹ ^ 209) 16384 (price e)
/-- **The price in figures**, and `Λ_s` for `2⁷²` attempts and nine honest members. -/
def PriceFigures : Prop := price (2⁻¹ ^ 44) ≤ 2 ^ (-80.6 : ℝ) ∧ price (2 ^ (-44.4 : ℝ)) ≤ 2 ^ (-80.9 : ℝ) ∧
  2 ^ 72 * 9 * 2 ^ (-80.6 : ℝ) ≤ (0.0232 : ℝ) ∧ 2 ^ 72 * 9 * 2 ^ (-80.9 : ℝ) ≤ (0.019 : ℝ)

/-! ## The printed programs -/
/-- The parts of the reference code that enter by their precision: normal values at 80 bits, radii at 64 bits, the threshold
that keeps a value at a centre, at 64 bits, and `κ⁻¹/D` and `φ/D` at 96 bits. -/
structure Series where
  normal : Word 192 → ℤ
  radius : ℕ → Word 128 → ℤ
  keep : ℤ → ℤ → ℤ
  (inverse phi : Pair → (Fin 128 → ℤ) → Fin 256 → ℤ)
structure Series.Sharp (σ : Series) (ρ : Row) : Prop where
  normal : ∀ x : Word 192, x.Kept → |σ.normal x / 2 ^ 80 - normalAt x| ≤ 2⁻¹ ^ 78
  radius : ∀ s < 63, ∀ u, |σ.radius s u / 2 ^ 64 - radiusAt s u| ≤ 2⁻¹ ^ 64
  keep : ∀ c : ℤ, JointTest.Keeps (c / 2 ^ 64) fun v => σ.keep c v / 2 ^ 64
  /-- Relative errors at each root, for `φ = κ⁻²/(1 + √(1 - Γ κ⁻²))`. -/
  key : ∀ x κ, ρ.Passes x κ → ∀ j, let K := ρ.checked x κ; let k := (value K.kappa j).re
    ‖k * value (fun t => ρ.D * σ.inverse x κ t / 2 ^ 96) j - 1‖ ≤ 2⁻¹ ^ 77 ∧
    ‖(k ^ 2 * (1 + √(1 - K.load j / k ^ 2)) : ℝ) * value (fun t => ρ.D * σ.phi x κ t / 2 ^ 96) j - 1‖ ≤ 2⁻¹ ^ 65

namespace Spec
/-- `x/2^s` to the nearest integer, with ties away from zero, and with ties up. -/
def nearest (x : ℤ) (s : ℕ) : ℤ := x.sign * ((|x| + 2 ^ (s - 1)) / 2 ^ s)
def nearestUp (x : ℤ) (s : ℕ) : ℤ := (x + 2 ^ (s - 1)) / 2 ^ s
/-- The direction at 80 bits: the norm at 112 bits, its inverse at 120 bits, and each product rounded once. -/
def direction (z : Fin 257 → ℤ) (t : Fin 257) : ℤ := nearest (z t * (2 ^ 232 / ((∑ i, z i ^ 2) * 2 ^ 64).sqrt)) 120
/-- `O y` at 80 bits. Each reflection takes its coefficient to 120 bits and rounds each entry once. -/
def turned (ω : Fin 257 → Fin 129 → Words) (y : Fin 257 → ℤ) : Fin 257 → ℤ := (List.finRange 257).foldr
  (fun t z i => z i - nearestUp ((2 * (∑ l, mirror ω t l * z l) * 2 ^ 40).tdiv (∑ l, mirror ω t l ^ 2) * mirror ω t i) 40)
  fun i => -sign ω i * y i
/-- The variances of `Σ₀` as fractions: on the first part, on polynomial 7 of a centred row, and on the other polynomials. -/
def variance (ρ : Row) (b : Fin 3) : ℕ × ℕ := if b = 0 then (ρ.dev₁ ^ 2 - 256 * ρ.T', ρ.T') else
  (12 * (if b = 1 ∧ ρ.dev₀ ≠ 0 then ρ.dev₀ else ρ.dev₂) ^ 2 - ρ.T' * ρ.cell ^ 2 - 256 * (12 * ρ.T'), 12 * ρ.T')
/-- The variance that polynomial `p` has. A plain row has two. -/
def part (ρ : Row) (p : Fin 15) : Fin 3 := if p.val < 7 then 0 else if p.val = 7 ∧ ρ.dev₀ ≠ 0 then 1 else 2
/-- Fifteen polynomials in a row. -/
def flat (x : Pair) : Nonce := fun i => if h : i.val < 7 * 256 then x.1 ⟨i, h⟩ else x.2 ⟨i - 7 * 256, by omega⟩
def poly (n : Nonce) (p : Fin 15) (k : Fin 256) : ℤ := n (finProdFinEquiv (p, k))
section
open Rime.Lemmas.Sampler
/-- The value of lane `g` of Sample1 on the bits `X` of one string, and its tie. -/
def lane (B : Blk) (X : ℕ → Bool) (g : ℕ) : ℤ × Bool :=
  let idx := bitsNat X (g + 4 * ·) 8; let hi := bitsNat X (36 + g + 4 * ·) 36
  let lo := bitsNat (fun r => (X (180 + r) ^^ X (240 + g + r)) ^^ X (303 + 2 * g + r)) id 60
  (2 ^ B.m.length * (magOf B idx hi lo : ℤ) * (if X (32 + g) then -1 else 1) + ladSum B.m (fun r => X (369 + g + 4 * r)) - half B.m,
    decide (hi = (B.thr.getD idx 0).fdiv (2 ^ 60)))
/-- One try of Sample1 at the variance `v`. Bit `p` of string `i` is bit `i` of word `p`, and four ties in one string fail. -/
def tryOne (v : ℕ × ℕ) (w : Fin (369 + 4 * (ladder v.1 v.2).sum) → Word 64) : Option (Fin 256 → ℤ) :=
  let at' (i g : ℕ) := lane (blk v.1 v.2) (fun p => if h : p < _ then (w ⟨p, h⟩).val.testBit i else false) g
  if ∃ i < 64, ∀ g < 4, (at' i g).2 then none else some fun c => (at' (c % 64) (c / 64)).1
end
/-- Step 4: Rime's sampler for ML-DSA-87, and then on a centred row Sample1 on new words in place of polynomial 7. Each is drawn again at a failure. -/
def sampled (ρ : Row) : PMF Nonce := do
  let x ← given ((Common.unif Rime.Mldsa87.Strings).map (Rime.Mldsa87.gaussianSample (variance ρ 0) (variance ρ 2))) (·.isSome)
  if ρ.dev₀ = 0 then pure (flat (x.getD 0)) else
    let y ← given ((Common.unif _).map (tryOne (variance ρ 1))) (·.isSome)
    pure fun i => if i.divNat.val = 7 then y.getD 0 i.modNat else flat (x.getD 0) i
/-- The sum of `x_p* n_p` over the variance of `p` and over `d`, at 96 bits, with one quotient for each variance. -/
def weighed (ρ : Row) (x : Pair) (n : Nonce) (d : ℤ) (t : Fin 256) : ℤ := ∑ b, ((∑ p with part ρ p = b,
  polyMul (conjugate (poly (flat x) p)) (poly n p) t) * ((variance ρ b).2 * 2 ^ 96)).tdiv ((variance ρ b).1 * d)
/-- The product of two elements at 96 bits, with each term rounded. -/
def wide (a b : Fin 256 → ℤ) (k : Fin 256) : ℤ := ∑ e, nearest ((if e ≤ k then b (k - e) else -b (k - e)) * a e) 96
/-- Steps 4 and 5: `w` and `κ⁻¹ g₀ - φ w` at 96 bits, the latter kept at 80, and the centre at 64. -/
def centre (ρ : Row) (x : Pair) (inverse phi : Fin 256 → ℤ) (g : Fin 257 → ℤ) (n : Nonce) (i : Fin (15 * 256)) : ℤ :=
  let h (t : Fin 256) := nearestUp (wide inverse (fun e => g e.castSucc * 2 ^ 16) t - wide phi (weighed ρ x n ρ.D) t) 16
  n i * 2 ^ 64 + nearestUp (polyMul h (poly (flat x) i.divNat) i.modNat) 16
/-- The score in nats at 80 bits, with `1/S` at 126 bits. -/
def padded (ρ : Row) (κ : Fin 128 → ℤ) (g : Fin 257 → ℤ) (c : Chal) : ℤ :=
  let inverse : ℤ := 58966440806378323534486035691038621100 * ρ.m₀ / (9 ^ 6 * 6); let k := polyMul (selfAdjoint κ) c
  let sum := ∑ t, k t * g t.castSucc + nearest (((ρ.b ^ 2 - ∑ t, k t ^ 2) * 2 ^ 160).sqrt * g (Fin.last 256)) 80 +
    nearest (ρ.b ^ 2 * 2 ^ 32 * inverse) 79
  (-nearest (sum * inverse) 126)
/-- Score plus dither in units at 56 bits, with `1/u₀` at 80 bits. -/
def inUnits (θ z : ℤ) : ℤ := nearest ((θ * 2 ^ 14 + z - 2 ^ 65) * 719126489148627781855033222098769391) 118
end Spec
/-- The printed programs. A party keeps the direction, and then the radius and the latent, as integers. -/
def programs (ρ : Row) (σ : Series) : RowRoutine ρ .spec where
  Fixed := Fin 257 → ℤ
  Latent := ℤ × (Fin 257 → ℤ)
  fix z := Spec.direction fun t => σ.normal (z t)
  direction f := WithLp.toLp 2 fun t => f t / 2 ^ 80
  draw f ω s u := (σ.radius s u, fun t => Spec.nearest (σ.radius s u * Spec.turned ω f t) 64)
  radius g := g.1 / 2 ^ 64
  base := Spec.sampled ρ
  centre x κ g n i := Spec.centre ρ x (σ.inverse x κ) (σ.phi x κ) g.2 n i / 2 ^ 64
  keep x κ g n i v := σ.keep (Spec.centre ρ x (σ.inverse x κ) (σ.phi x κ) g.2 n i) v / 2 ^ 64
  score κ g c := Spec.padded ρ κ g.2 c / 2 ^ 80
  units κ g c v := Spec.inUnits (Spec.padded ρ κ g.2 c) (σ.normal v) / 2 ^ 56
/-- The printed programs at each row. -/
def Dealer.programs (Δ : Dealer ρ) (σ : ℕ → Series) : Routine Δ .spec :=
  let P (t : ℕ) := Game.programs (Δ.row t) (σ t)
  ⟨Fin 257 → ℤ, ℤ × (Fin 257 → ℤ), fun t => (P t).fix, fun t => (P t).direction, fun t => (P t).draw, fun t => (P t).radius, fun t => (P t).base,
    fun t => (P t).centre, fun t => (P t).keep, fun t => (P t).score, fun t => (P t).units⟩
/-- **The printed programs meet the table.** -/
def ProgramsMeet : Prop := ∀ ρ ∈ rows, ∀ σ : Series, σ.Sharp ρ → (programs ρ σ).Meets (2 ^ (-44.4 : ℝ))
/-- **Some series are sharp**: the roundings of the exact values. -/
def SharpExists : Prop := ∀ ρ ∈ rows, ∃ σ : Series, σ.Sharp ρ
/-- **Control.** On a centred row, exact Gaussian values at the two widths of a plain build miss the bound of the table on `n₀`. -/
def TwoWidthsMiss : Prop := ∀ ρ ∈ rows, ρ.Centred →
  ¬ renyi 16384 (gaussVec (ρ.sized { ρ.size with dev₀ := 0 }).devs) (gaussVec ρ.devs) ≤ .ofReal (Real.exp (16383 * 2 ^ (-81.7 : ℝ)))

/-! ## Corollary 1 on the rows of corollary 3 -/
/-- A claim for all settings, routines that meet the table and adversaries, on the bound `Bound x` for the advantage `x` with exact draws. -/
def Sampling (claim : ∀ (Γ : Setting) (_ : Finset (Party Γ.ρ)) (_ : Numbers) (_Qr : ℕ) (_ : Adversary (scheme₃ Γ) (Forgery (types Γ)))
    (_Bound : ℝ → Prop), Prop) : Prop :=
  ∀ (Γ : Setting) (P : Routine Γ.Δ Γ.R) e C (n : Numbers) Qr A, Γ.ρ ∈ rows → Γ.Δ.OnRows → Γ.Δ.Sound n.R → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e →
    P.draws.Counted n A → claim Γ C n Qr (P.draws.recast A) fun x =>
      P.draws.advantage C n Qr A ≤ redrawn (n.Qa * honest C) (2⁻¹ ^ 209) 16384 (price e) x
/-- **Samplers give way to exact draws.** -/
def Sampled : Prop := Sampling fun _ C n Qr A Bound => Bound (advantage₃ C n Qr A) ∧ Counted₃ n A
/-- **Unforgeability with samplers.** The bound of `Unforgeable` stands under the power. -/
def SampledUnforgeable : Prop := Sampling fun Γ C n Qr A Bound => ∀ (U : PieceSet Γ.ρ) j, Γ.Specified n → C ⊆ U.1 →
  let n' := n.extracted; let Q : ℝ := n'.realized.calls
  let B := forger n'.realized C U j (realize C n.Qa n.Qs Qr (extracting C n.Qa n.Qs Qr A))
  Bound (proofLoss n Γ.ρ.N + poolLoss n' Qr Γ.ρ.N + 9.2 * n.Qa / 2 ^ 169 + 2⁻¹ ^ 285 + 3 * Q ^ 2 / 2 ^ 513 + 46 * Q / 2 ^ 256 +
    2 ^ (0.41 : ℝ) * n.R * max (2⁻¹ ^ 192) (hardness U B + n.Qa * n.spill + (Q + 2 ^ 102) ^ 2 / 2 ^ 513)) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n'.realized.calls + (64 * (n.L + 1) + 2) * n.Qa)

end Glaze.Game
