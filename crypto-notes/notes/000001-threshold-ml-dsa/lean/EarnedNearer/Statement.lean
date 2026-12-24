import RimeCapped.Statement.Constants
/-! # The cost of a masked sum of clipped tests

This is Lemma A1 of proofs/rime-earned-nearer.md. Each of t holders (honest signers of a set) draws a Gaussian nonce on
a fixed coset and keeps it by a test that is clipped at 1. Masks show only the sum of the kept nonces. The claim bounds the Rényi moment
of this sum against the sum of ideal nonces by a sum of costs γ_t(ν_i), one for each shift, whatever the angles between the shifts. A
further claim has the case of one holder, where γ₁ is the cost Γ_rel of a release.

The matrix has any shape modulo q, and the covariance Σ is any positive diagonal. Witness/ reads MaskedSum at [A | I] in the format of
ML-DSA-87, and on the draws of RimeCapped.Prices in that of ML-DSA-65. The constants are those of RimeCapped.Choice: the share ζ₁ and the
error ε₁ of smoothing, ζ' and g₀ of narrowing, the order a and the error d₀ of a test. It defines e₁ = (1 + ε₁)/(1 - ε₁), the factor e_n of
narrowing, Θ = ν N/√(1 - ζ') + ν²/2 - ln M (wide), the clipped mass e_n (E Θ⁺ + M d₀) (clip) and Γ_rel (releaseCost). Its fields δ, R, Γ0,
p, piece, nonce and finer are not read.

Three premises of the lemma in that file are not needed. The shifts may pass ν² = 2 ln M, goodness is read at the one Σ in use, and for t ≥ 2 the test
need not accept surely where θ ≥ 0.

The model gives these for free. All t tests have accepted. Cosets and shifts are fixed before the draws, draws are exact, and the coins
of the tests are fresh and independent. All holders share A, Σ, M and d₀, and nonces are integer vectors centred at 0, so shifted cosets
and shaped nonces are outside. The claim says nothing if a response shows alone. Where g 𝖿 > 2^-10 the cost is 𝖿, which is at least Γ_rel.

Left out: the masks themselves (the claim starts from a release that draws the sum alone), flags and images, which show for each
holder, samplers, the games, Theorem A2 of that file and the costs at the levels of the rows. No game of RimeCapped or RimeEarned uses this claim. -/
noncomputable section
namespace EarnedNearer
open Classical Finset MeasureTheory ProbabilityTheory Real Common RimeCapped
open Smoothing (epsM dualVar red)
open scoped ENNReal Matrix
variable {k ι : Type} [Fintype k] [DecidableEq k] [Fintype ι]

/-- The distribution with masses in proportion to f. It has this meaning if f has a finite positive sum. -/
def weighted {α : Type} [Inhabited α] (f : α → ℝ) : PMF α :=
  let w : α → ℝ≥0∞ := fun x => .ofReal (f x)
  if h : tsum w ≠ 0 ∧ tsum w ≠ ⊤ then .normalize w h.1 h.2 else pure default
/-- The normal density φ_Σ, for the diagonal V of Σ. -/
def phi (V x : ι → ℝ) : ℝ := ∏ j, dens (V j) (x j)
/-- The length ν of a shift under Σ. -/
def len (V v : ι → ℝ) : ℝ := √(∑ j, v j ^ 2 / V j)
/-- The exponent θ = ln (φ_Σ(y + v) / M φ_Σ(y)) of the test. -/
def theta (V : ι → ℝ) (M : ℝ) (v : ι → ℝ) (y : ι → ℤ) : ℝ := log (phi V (fun j => y j + v j) / (M * phi V fun j => y j))
/-- A chance r to accept at the exponent θ lies in [min(1, e^θ) - d₀, min(1, e^θ)]. -/
def InBand (d0 θ r : ℝ) : Prop := 0 ≤ r ∧ min 1 (exp θ) - d0 ≤ r ∧ r ≤ min 1 (exp θ)
/-- The dual sum at ζ₁ Σ is at most ε₁. It is the sum of exp(-2 π² ζ₁ d ⬝ Σ d) over the pairs (a, n) other than (0, 0), for
d = Aᵀ a / q + n. So a good matrix is onto, for ε₁ < 1. -/
def Good (κ : Choice) (A : Matrix k ι Fq) (V : ι → ℝ) : Prop := epsM A (fun j => dualVar (κ.ζ * V j)) ≤ κ.ε
/-- The sum of t independent draws, where draw i has the weight f i on the coset of w i. -/
def sumOf {t : ℕ} (A : Matrix k ι Fq) (w : Fin t → k → Fq) (f : Fin t → (ι → ℤ) → ℝ) : PMF (ι → ℤ) :=
  (fun y => ∑ i, y i) <$> each t fun i => weighted fun y => if A *ᵥ red y = w i then f i y else 0

section costs
variable (κ : Choice) (h0 M : ℝ) (g t : ℕ) (ν : ℝ)
/-- e°_n: the e_n of narrowing with 2 ζ₁ for ζ₁, at a free choice h₀ of its own in place of g₀. -/
def enHalf : ℝ := ({ κ with ζ := 2 * κ.ζ, g0 := h0 } : Choice).en
/-- The mean of Θ⁺ Θ'⁺ on two standard normal values of correlation 1/t. They share a part u of variance 1/t, and each has a part of
its own, so the mean given u is a square. -/
def pairMean : ℝ :=
  ∫ u, (∫ z, max (κ.wide M ν (√(1 / t) * u + √(1 - 1 / t) * z)) 0 ∂gaussianReal 0 1) ^ 2 ∂gaussianReal 0 1
/-- 𝗇_t(ν) bounds the norm of the deficit of one test, given the sum. -/
def norm2 : ℝ := κ.e1 ^ (2 * t) * enHalf κ h0 * √(pairMean κ M t ν) + κ.e1 * κ.d0 * M * exp (ν ^ 2 / 2)
/-- 𝖿(ν) pays the largest ratio of a kept nonce to an ideal one. -/
def first : ℝ := -κ.a * log (1 - κ.clip M ν)
/-- γ_t(ν) for t ≥ 2, with ξ = 2^-10, where g bounds the number of holders. -/
def gamma : ℝ :=
  if g * first κ M ν ≤ 1 / 2 ^ 10 then min (first κ M ν) (t * κ.a ^ 2 / 2 * exp (1 / 2 ^ 10) * norm2 κ h0 M t ν ^ 2) else first κ M ν
end costs

/-- The premises on the constants, where M is the constant of the test. -/
structure Fit (κ : Choice) (h0 M : ℝ) (g t : ℕ) : Prop where
  smoothing : (0 < κ.ζ ∧ 2 * κ.ζ < 1) ∧ (0 ≤ κ.ε ∧ κ.ε ≤ 1 / 2 ^ 30) ∧ (0 < κ.ζ' ∧ κ.ζ' < 1) ∧ 0 < κ.g0 ∧ 0 < h0
  orders : 1 < M ∧ 2 ≤ κ.a ∧ 0 ≤ κ.d0
  holders : 2 ≤ t ∧ t ≤ g

/-- **Lemma A1, the bound.** Take a good matrix, t cosets, t shifts v i with clipped masses of at most 1/2, and tests that accept with chances p i in the band.
The real sum has the weights φ_Σ(y) p_i(y), and the ideal sum has φ_Σ(y + v_i). For the ratio X of the real to the ideal mass, the mean
of X^a under the ideal sum is at most exp ∑ γ_t(ν_i). -/
def MaskedSum : Prop := ∀ (k ι : Type) [Fintype k] [DecidableEq k] [Fintype ι] (A : Matrix k ι Fq) (V : ι → ℝ) κ h0 M g t,
  Fit κ h0 M g t → (∀ j, 0 < V j) → Good κ A V →
  ∀ (w : Fin t → k → Fq) (v : Fin t → ι → ℝ) (p : Fin t → (ι → ℤ) → ℝ),
    (∀ i, κ.clip M (len V (v i)) ≤ 1 / 2) → (∀ i y, InBand κ.d0 (theta V M (v i) y) (p i y)) →
    renyi κ.a (sumOf A w fun i y => phi V (fun j => y j) * p i y) (sumOf A w fun i y => phi V fun j => y j + v i j) ≤
      .ofReal (exp (∑ i, gamma κ h0 M g t (len V (v i))))
/-- Under the same premises both weights of each holder have finite positive sums, so each draw has the meaning that is meant. -/
def Masses : Prop := ∀ (k ι : Type) [Fintype k] [DecidableEq k] [Fintype ι] (A : Matrix k ι Fq) (V : ι → ℝ) κ h0 M g t,
  Fit κ h0 M g t → (∀ j, 0 < V j) → Good κ A V → ∀ (w : k → Fq) (v : ι → ℝ) (p : (ι → ℤ) → ℝ),
    κ.clip M (len V v) ≤ 1 / 2 → (∀ y, InBand κ.d0 (theta V M v y) (p y)) →
    ∀ f ∈ [fun y : ι → ℤ => phi V (fun j => y j) * p y, fun y => phi V fun j => y j + v j],
      let s := ∑' y, ENNReal.ofReal (if A *ᵥ red y = w then f y else 0); s ≠ 0 ∧ s ≠ ⊤
/-- **One holder.** For a test that also accepts surely where θ ≥ 0, the kept nonce itself costs γ₁ = Γ_rel. Here h₀, g and t play no part. -/
def Alone : Prop := ∀ (k ι : Type) [Fintype k] [DecidableEq k] [Fintype ι] (A : Matrix k ι Fq) (V : ι → ℝ) κ h0 M g t,
  Fit κ h0 M g t → (∀ j, 0 < V j) → Good κ A V → ∀ (w : k → Fq) (v : ι → ℝ) (p : (ι → ℤ) → ℝ), κ.clip M (len V v) ≤ 1 / 2 →
    (∀ y, InBand κ.d0 (theta V M v y) (p y) ∧ (0 ≤ theta V M v y → p y = 1)) →
    renyi κ.a (weighted fun y : ι → ℤ => if A *ᵥ red y = w then phi V (fun j => y j) * p y else 0)
      (weighted fun y : ι → ℤ => if A *ᵥ red y = w then phi V fun j => y j + v j else 0) ≤ .ofReal (exp (κ.releaseCost M (len V v)))
/-- **Lemma A1, the costs.** The clipped mass, γ_t and Γ_rel are not negative, and do not fall as ν grows while the clipped mass stays at
most 1/2. -/
def Rises : Prop := ∀ κ h0 M g t, Fit κ h0 M g t → ∀ ν ν', 0 ≤ ν → ν ≤ ν' → κ.clip M ν' ≤ 1 / 2 →
  ∀ f ∈ [κ.clip M, gamma κ h0 M g t, κ.releaseCost M], 0 ≤ f ν ∧ f ν ≤ f ν'
end EarnedNearer
