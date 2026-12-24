import MoulinMajority.Live.Attempt
import Common.Smoothing.Statement
import Moulin.Model.Reduction
import Moulin.Statement.Nonce
import Moulin.Proof.Live.ChallengeTail
/-! # A proved chance of success for one attempt: the steps

An accepted attempt shows z = y + c s, which is close to a normal vector on the integers. On such a vector the commitment is
nearly uniform. The attempt succeeds if one offset alone has a low score, its challenge passes the filter, and few
coefficients cross a boundary of the high bits. Proof/JoinOne adds three steps: one mean square serves all offsets, a line in it
lies under the weight of good vectors, and the mean square also bounds the chance of a wide gap. -/
noncomputable section
namespace MoulinMajority.Live.Hints
open Common Finset Moulin.Proof MoulinMajority.Correct Classical Shared.Games
open Moulin.Live (Chal49)
open scoped ENNReal

abbrev Reals := Vec 5 ℝ × Vec 6 ℝ
abbrev row : Row := Class.c32.row
/-- The deviation of a coefficient of z: that of the dither with that of the scaled nonce. -/
def wide (d : ℕ × ℕ) (lift : ℕ) : ℝ := √(Chain.width d ^ 2 + (q * lift / Moulin.P) ^ 2 * Moulin.variance)
def s₁ : ℝ := wide row.d1 row.lift1
def s₂ : ℝ := wide row.d2 row.lift2
def bell (s t : ℝ) : ℝ≥0∞ := .ofReal (Smoothing.density s t)
/-- The sum of F over integer pairs, weighted by normal densities around κ. -/
def ideal (κ : Reals) (F : Pair → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' z : Pair, (∏ i, bell s₁ (z.1 i - κ.1 i)) * (∏ i, bell s₂ (z.2 i - κ.2 i)) * F z
/-- The centres that typical dithers and roundings leave. -/
def Small (κ : Reals) : Prop := (∀ j, |κ.1 j| ≤ 144100) ∧ (∀ i, |κ.2 i| ≤ 22500) ∧ ∑ i, κ.2 i ^ 2 ≤ 1536 * 2420 ^ 2
/-- The nonce y = z - c s. -/
def nonceOf (k : Pair) (c : Fin 256 → ℤ) (z : Pair) : Both Fq := (modq z.1 - scale c (modq k.1), modq z.2 - scale c (modq k.2))
/-- With the offset of least score and the challenge c, the three bounds hold. -/
def Good (rho : Rho) (A : Mat) (k : Pair) (c : Fin 256 → ℤ) (z : Pair) : Prop :=
  let y := nonceOf k c z; let p : Pick := ⟨least row A (digitsOf A y) 0, [], c⟩; Short A k y p (signatureOf rho A k y p)
/-- Around each small centre, the first challenge passes the filter and gives a good z with weight at least γ. -/
def Succeeds (γ : ℝ) (A : Mat) (k : Pair) : Prop := ∀ rho κ, Small κ →
  .ofReal γ ≤ mean (unif Chal49) fun c => ind (Filter c.1) * ideal κ fun z => ind (Good rho A k c.1 z)
/-- **From the attempt to normal vectors.** -/
def Transfer : Prop := ∀ (G : Setup) (π : Past G) rho A k i (γ : ℝ), π.Ok → InRange k → Passes row k → 0 ≤ γ → Succeeds γ A k →
  π.fails rho A k i ≤ .ofReal (1 - 0.58 * γ + 1 / 2 ^ 54)

/-! ## Scores, crossings and the least offset -/
/-- The place of a digit within the range of its high bits. -/
def res (x : ZMod (2 ^ 14)) : ZMod 1024 := (x.val + 512 : ℕ)
/-- The score of one place. -/
def ψ (r : ZMod 1024) : ℕ := (|(r.val : ℤ) - 512| - 390).toNat ^ 2
def θ : ℝ := q / 2 ^ 14
/-- The error of rounding a to 14 bits. -/
def slip (a : Fq) : ℝ := a.val - θ * ((2 ^ 15 * a.val + q) / (2 * q) : ℕ)
def slips (A : Mat) (n : Fin 8192) (i : Fin (6 * 256)) : ℝ :=
  slip (rot (n.val : ZMod 512) (column A 0) i) + slip (rot (n.val / 512 : ℕ) (column A 1) i)
/-- The product c t₀. -/
def tilt (A : Mat) (k : Pair) (c : Fin 256 → ℤ) : Vec 6 ℤ := scale c (Correct.low (image A k))
/-- The fixed part of the distance between the commitment and the verifier's vector. -/
def lean (A : Mat) (k : Pair) (c : Fin 256 → ℤ) (κ : Reals) (n : Fin 8192) (i : Fin (6 * 256)) : ℝ := tilt A k c i + slips A n i - κ.2 i
/-- From the place r, the move x - L may reach a boundary of the high bits. -/
def Crosses (r : ZMod 1024) (L x : ℝ) : Prop := θ * r.val - 259 ≤ x - L ∨ θ * (1024 - r.val) - 259 ≤ L - x
/-- The places of z at the offset n. -/
def places (A : Mat) (k : Pair) (c : Fin 256 → ℤ) (z : Pair) (n : Fin 8192) (i : Fin (6 * 256)) : ZMod 1024 :=
  res (moved A (digitsOf A (nonceOf k c z)) n i)
def total (r : Fin (6 * 256) → ZMod 1024) : ℕ := ∑ i, ψ (r i)
def Long (z : Pair) : Prop := ∃ j, 524091 ≤ |z.1 j|
def Wide (u : Vec 6 ℤ) (z : Pair) : Prop := ∃ i, 261119 ≤ |z.2 i - u i|
/-- **Counting.** An offset in B is the least one and good, or needs many hints, or meets another low offset, or z is too long. -/
def Counting : Prop := (∀ a, |slip a| ≤ 256) ∧ ∀ rho A k c (κ : Reals) z (s₀ : ℕ) (B : (Fin (6 * 256) → ZMod 1024) → Prop),
  (∀ r, B r → total r ≤ s₀) → let r := places A k c z
  ∑ n, ind (B (r n)) ≤ ind (Good rho A k c z) +
    ∑ n, ind (B (r n) ∧ 56 ≤ #{i | Crosses (r n i) (lean A k c κ n i) (z.2 i - κ.2 i)}) +
    ∑ n, ∑ n' with n' < n, ind (total (r n) ≤ s₀ ∧ total (r n') ≤ s₀) + ∑ n, ind (B (r n) ∧ (Long z ∨ Wide (tilt A k c) z))

/-! ## Cosets -/
/-- The weight ω lies under a mixture of normal densities of deviation σ or more, with mass at most M. -/
def Mixed (σ : ℝ) (ω : ℤ → ℝ≥0∞) (M : ℝ≥0∞) : Prop := ∃ (a : ℤ → ℝ≥0∞) (s μ : ℤ → ℝ), (∀ j, σ ≤ s j) ∧ ∑' j, a j ≤ M ∧
  ∀ z : ℤ, ω z ≤ ∑' j, a j * bell (s j) (z - μ j)
def MixedRules : Prop := ∀ σ : ℝ, (∀ s μ, σ ≤ s → Mixed σ (fun z => bell s (z - μ)) 1) ∧
  (∀ ω ω' M M', Mixed σ ω M → Mixed σ ω' M' → Mixed σ (fun z => ω z + ω' z) (M + M')) ∧
  (∀ ω M c, Mixed σ ω M → Mixed σ (fun z => c * ω z) (c * M)) ∧
  (∀ ω ω' M M', Mixed σ ω M → (∀ z, ω' z ≤ ω z) → M ≤ M' → Mixed σ ω' M') ∧
  (∀ s μ T, σ ≤ s → 0 < s → 0 ≤ T → Mixed σ (fun z => bell s (z - μ) * ind (T ≤ |z - μ|)) (.ofReal (2 * Real.exp (-T ^ 2 / (2 * s ^ 2)))))
/-- **Upper bounds on cosets.** The weights may depend on the image. -/
def CosetLe : Prop := ∀ (ε σ₁ σ₂ : ℝ) A, 0 < σ₁ → 0 < σ₂ → Smoothing.Even ε σ₁ σ₂ A → ∀ (F : Vec 6 Fq → ℝ≥0∞)
  (ω₁ : Vec 6 Fq → Fin (5 * 256) → ℤ → ℝ≥0∞) (ω₂ : Vec 6 Fq → Fin (6 * 256) → ℤ → ℝ≥0∞)
  (M₁ : Vec 6 Fq → Fin (5 * 256) → ℝ≥0∞) (M₂ : Vec 6 Fq → Fin (6 * 256) → ℝ≥0∞),
  (∀ w j, Mixed σ₁ (ω₁ w j) (M₁ w j)) → (∀ w i, Mixed σ₂ (ω₂ w i) (M₂ w i)) →
  ∑' z : Pair, (∏ j, ω₁ (image A z) j (z.1 j)) * (∏ i, ω₂ (image A z) i (z.2 i)) * F (image A z) ≤
    .ofReal (1 + ε) * mean (unif (Vec 6 Fq)) fun w => (∏ j, M₁ w j) * (∏ i, M₂ w i) * F w
/-- **Lower bounds on cosets.** -/
def CosetGe : Prop := ∀ (ε σ₁ σ₂ : ℝ) A, 0 < σ₁ → 0 < σ₂ → Smoothing.Even ε σ₁ σ₂ A → σ₁ ≤ s₁ → σ₂ ≤ s₂ → ∀ κ (F : Vec 6 Fq → ℝ≥0∞),
  .ofReal (1 - ε) * mean (unif (Vec 6 Fq)) F ≤ ideal κ fun z => F (image A z)
/-- The places of a uniform vector: each has 8,184 of the q values, and one has a value more. -/
def Spread : Prop := ∀ (W : Vec 6 Fq), ∃ a : Fin (6 * 256) → ZMod 1024, ∀ Φ : (Fin (6 * 256) → ZMod 1024) → ℝ≥0∞,
  mean (unif (Vec 6 Fq)) (fun w => Φ fun i => res (enc' 14 (w + W) i)) =
    ∑ r : Fin (6 * 256) → ZMod 1024, (∏ i, ((8184 + if r i = a i then 1 else 0 : ℕ) / q : ℝ≥0∞)) * Φ r
/-- The shift of the places by the offset n. -/
def step (A : Mat) (n : Fin 8192) (i : Fin (6 * 256)) : ZMod 1024 :=
  ((enc' 14 (rot (n.val : ZMod 512) (column A 0)) i + enc' 14 (rot (n.val / 512 : ℕ) (column A 1)) i).val : ℕ)
def PlacesEq : Prop := ∀ A k c z n i, places A k c z n i = res (enc' 14 (image A z + -scale c (image A k)) i) + step A n i
/-- A certificate of smoothing with a narrow second part. -/
def Smooth : Prop := Smoothing.Mostly 69000 165 40 40 ∧ 69000 ≤ s₁ ∧ s₁ ≤ 69680 ∧ 17278 ≤ s₂ ∧ s₂ ≤ 17279

/-! ## Keys and challenges -/
/-- The squared length of t₀ is at most 1.126 times its mean. -/
def Light (A : Mat) (k : Pair) : Prop := ∑ i, (Correct.low (image A k) i : ℝ) ^ 2 ≤ 9671000000
def Keys : Prop := mean (unif Mat) (fun A => mean keyLaw fun k => ind ¬ Light A k) ≤ 1 / 2 ^ 21
/-- The share of challenges that pass the filter. -/
def share : ℝ≥0∞ := mean (unif Chal49) fun c => ind (Filter c.1)
/-- Under the filter, c t + m has the mean squared length 49 |t|² + |m|². -/
def FilteredMean : Prop := ∀ (t : Vec 6 ℤ) (m : Fin (6 * 256) → ℝ),
  mean (unif Chal49) (fun c => ind (Filter c.1) * .ofReal (∑ i, ((scale c.1 t i : ℤ) + m i) ^ 2)) =
    share * .ofReal (49 * ∑ i, (t i : ℝ) ^ 2 + ∑ i, m i ^ 2)
def Capped : Prop := ∀ t : Vec 6 ℤ, (∀ i, |t i| ≤ 4096) →
  mean (unif Chal49) (fun c => ind (∃ i, 170000 < |scale c.1 t i|)) ≤ .ofReal 0.000072
def Share : Prop := .ofReal 0.0636 ≤ share
def ShareMore : Prop := .ofReal 0.117 ≤ share

/-! ## Sums over places -/
/-- The sum of Φ under the law of the places, where place i has its extra value at a i. -/
def under (a : Fin (6 * 256) → ZMod 1024) (Φ : (Fin (6 * 256) → ZMod 1024) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ r : Fin (6 * 256) → ZMod 1024, (∏ i, ((8184 + if r i = a i then 1 else 0 : ℕ) / q : ℝ≥0∞)) * Φ r
/-- The score in units of 16, rounded up. -/
def bin (r : ZMod 1024) : ℕ := (ψ r + 15) / 16
/-- The rounded scores add up to m at most. -/
def Low (m : ℕ) (r : Fin (6 * 256) → ZMod 1024) : Prop := ∑ i, bin (r i) ≤ m
/-- The generating polynomial of one place with the weights g, and with g₀ for the extra value, which is put at score 0. -/
def gen (g : ZMod 1024 → ℝ) (g₀ : ℝ) : Polynomial ℝ :=
  Polynomial.C (g₀ / q) + ∑ r, Polynomial.monomial (bin r) (8184 / q * g r)
def cum (P : Polynomial ℝ) (m : ℕ) : ℝ := ∑ j ∈ range (m + 1), P.coeff j
/-- Within each class of scores, Φ lies under a line in L². -/
def Envelope (Φ : ZMod 1024 → ℝ → ℝ) (α β : ZMod 1024 → ℝ) : Prop := ∀ (f : ℕ → ℝ) (L : ℝ), (∀ j, 0 ≤ f j) → |L| ≤ 193012 →
  ∑ r, f (ψ r) * Φ r L ≤ ∑ r, f (ψ r) * (α r + β r * L ^ 2)
/-- The weight of low places with hints, at the mean square v. -/
def heavy (α β : ZMod 1024 → ℝ) (η v : ℝ) (m : ℕ) : ℝ := cum (gen (fun r => 1 + η * (α r + β r * v)) (1 + 3 * η) ^ 1536) m
/-- **Products of polynomials.** Unequal values of L² weigh no more than equal ones, and the weight is convex in v. -/
def Products : Prop := (∀ a m, .ofReal (cum (gen 1 0 ^ 1536) m) ≤ under a fun r => ind (Low m r)) ∧
  (∀ a m, under a (fun r => ind (Low m r)) ≤ .ofReal (cum (gen 1 1 ^ 1536) m)) ∧
  (∀ a m Φ α β (η v : ℝ) (L : Fin (6 * 256) → ℝ), 0 ≤ η → (∀ r x, 0 ≤ Φ r x ∧ Φ r x ≤ 3) → (∀ r, 0 ≤ α r ∧ 0 ≤ β r) → Envelope Φ α β →
    (∀ i, |L i| ≤ 193012) → ∑ i, L i ^ 2 ≤ 1536 * v →
    under a (fun r => ind (Low m r) * ∏ i, .ofReal (1 + η * Φ (r i) (L i))) ≤ .ofReal (heavy α β η v m)) ∧
  (∀ m α β η, 0 ≤ η → (∀ r, 0 ≤ α r ∧ 0 ≤ β r) → ConvexOn ℝ (Set.Ici 0) fun v => heavy α β η v m) ∧
  ∀ a b Φ, under a (fun r => Φ (r + b)) = under (a + b) Φ
/-- The class of a place: its distance from a boundary, up to 122. -/
def cls (r : ZMod 1024) : ℕ := min 122 (min r.val (1024 - r.val))
/-- **Crossings.** The lines have the coefficients a/2^40 and b/2^72, by class. -/
def Crossing (a b : List ℕ) : Prop := ∃ Φ : ZMod 1024 → ℝ → ℝ, (∀ r x, 0 ≤ Φ r x ∧ Φ r x ≤ 3) ∧
  (∀ r L κ, Mixed 165 (fun z => bell s₂ (z - κ) * ind (Crosses r L (z - κ))) (.ofReal (Φ r L))) ∧
  Envelope Φ (fun r => a.getD (cls r) 0 / 2 ^ 40) fun r => b.getD (cls r) 0 / 2 ^ 72
/-- Two offsets are low together with a total weight of at most z. -/
def Apart (s₀ : ℕ) (z : ℝ) (A : Mat) : Prop := ∀ a,
  ∑ n, ∑ n' with n' < n, under a (fun r => ind (total (r + step A n) ≤ s₀ ∧ total (r + step A n') ≤ s₀)) ≤ .ofReal z
/-- **Pairs.** -/
def Pairs (s₀ : ℕ) (z : ℝ) : Prop := mean (unif Mat) (fun A => ind ¬ Apart s₀ z A) ≤ 1 / 2 ^ 21
end MoulinMajority.Live.Hints
