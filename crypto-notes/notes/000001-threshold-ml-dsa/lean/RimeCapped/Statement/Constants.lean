import RimeCapped.Statement.Laws
import Common.Smoothing.Proof.Defs
import Common.Tools.Mean
/-! # The constants of the bound, and its premises -/
noncomputable section
namespace RimeCapped
open Classical Finset Function MeasureTheory ProbabilityTheory Real Common Row
open Smoothing (epsM barA dualVar)

/-- The free choices of the proof: the share ζ₁ and the error ε₁ of smoothing, the chance δ of a matrix that is not good, ζ' and g₀ of Lemma 1, the
order a, the split R, the threshold Γ₀, the error d₀ of the test, the rates p_z, and the logarithms of the divergences of a piece, a nonce and a
refinement from their exact laws. -/
structure Choice where (ζ ε δ ζ' g0 a R Γ0 d0 : ℝ) (p : ℕ → ℝ) (piece nonce finer : ℝ)
variable (ρ : Row) (κ : Choice)

/-- The dual sum at ζ₁ Σ(I) is at most ε₁ for each set I. It is the sum of exp(-2 π² ζ₁ d ⬝ Σ(I) d) over the nonzero d in the dual of the kernel of
[A | I]. -/
def Good (A : Mat) : Prop := ∀ I : Places ρ.m,
  epsM (barA A) (Sum.elim (fun _ => dualVar (κ.ζ * ρ.V1)) fun p => dualVar (κ.ζ * var I (finProdFinEquiv p))) ≤ κ.ε
/-- The values of H at the inputs of 48 bytes are balanced if no challenge has more than 1 + 2^-74 times its uniform mass. -/
def Balanced (g : Seed → Out) : Prop :=
  ∀ c ∈ Ball, ((fun x => sampleInBall (g x)) <$> unif Seed) c ≤ .ofReal ((1 + 1 / 2 ^ 74) / #Ball)
/-- The table of H that holds these values alone. -/
def preload (g : Seed → Out) (y : Bytes) : Option Out := if y.length = 48 then some (g fun i => y.getD i 0) else none

namespace Choice
def e1 : ℝ := (1 + κ.ε) / (1 - κ.ε)
/-- ε_n and e_n of Lemma 1. -/
def narrow : ℝ := (κ.ε * exp (κ.ζ * κ.g0 ^ 2 / (2 * (1 - κ.ζ))) + (1 + κ.ε) * (gaussianReal 0 1).real {z | κ.g0 * √κ.ζ' < |z|}) / √κ.ζ'
def en : ℝ := (1 + κ.narrow) / (1 - κ.ε)
/-- The order a₀ = a (1 - 1/R) that is left. -/
def a0 : ℝ := κ.a * (1 - 1 / κ.R)
variable (M : ℝ)
/-- Θ, a slightly wider copy of θ under an ideal release, at the length ν and the standard normal value z. -/
def wide (ν z : ℝ) : ℝ := ν * z / √(1 - κ.ζ') + ν ^ 2 / 2 - log M
/-- The clipped mass. -/
def clip (ν : ℝ) : ℝ := κ.en * (∫ z, max (κ.wide M ν z) 0 ∂gaussianReal 0 1 + M * κ.d0)
/-- The costs Γ_flag of a flag and Γ_rel of a release. -/
def flagCost (ν : ℝ) : ℝ := let y := 3 * κ.ε + κ.en * κ.clip M ν
  κ.a ^ 2 * y ^ 2 / (2 * (M - 1)) * exp (κ.a * y * max 1 (1 / (M - 1)))
def releaseCost (ν : ℝ) : ℝ :=
  let G := 1 / M * ∫ z, (let y := κ.wide M ν z; if 0 < y then exp (-κ.a * y) - 1 + κ.a * y else 0) ∂gaussianReal 0 1
  min (exp (2 * κ.a * κ.clip M ν) * κ.en * M * (G + κ.a ^ 2 * κ.d0 ^ 2 * M * exp (ν ^ 2) / 2)) (-κ.a * log (1 - κ.clip M ν))
def psi (ν : ℝ) : ℝ := (1 - 1 / M) * exp (κ.R * κ.flagCost M ν) +
  1 / M * exp (κ.R * κ.flagCost M ν + κ.R * max (κ.releaseCost M ν - κ.Γ0) 0) - 1
end Choice

/-- J p_ok, where p_ok is the chance that the scores of 1,536 uniform values modulo L sum to at most S₀. -/
def offers : ℝ := ρ.J * ((unif ρ.Low).toOuterMeasure {b | ∑ p, ρ.score (b p) ≤ ρ.S0}).toReal
/-- Λ. The first term pays each response at the threshold. The second pays flags at their mean, and what any attempt would cost above the threshold. -/
def loss : ℝ := ρ.Q * κ.Γ0 + (1 + 1 / 2 ^ 74) * (ρ.Qa * offers ρ / κ.R) *
  (κ.psi ρ.M (ρ.level 0) + ∑ z ∈ range ρ.Z, κ.p z * (κ.psi ρ.M (ρ.level (z + 1)) - κ.psi ρ.M (ρ.level z))) + 2 ^ 24 * κ.a * ρ.Qa * (κ.e1 - 1)
/-- The share of the pairs (I, c) of a set and a challenge of weight 49 that meet E. -/
def share (E : Places ρ.m × Challenge → Prop) : ℝ := #{y ∈ univ ×ˢ Ball | E y} / (Fintype.card (Places ρ.m) * #Ball)
/-- The bound on the mean rate above the length ν, and the rate p_Z. -/
def meanRate (ν : ℝ) : ℝ := 2 * exp (ρ.Ω0 - ρ.χ * ν ^ 2)
def topRate : ℝ := 2 ^ 130 * meanRate ρ (ρ.level ρ.Z)
/-- The chance of at most c hits in n trials at the rate p. -/
def binomial (n c : ℕ) (p : ℝ) : ℝ := ∑ k ∈ range (c + 1), n.choose k * p ^ k * (1 - p) ^ (n - k)
/-- The pair is admitted, and its shift is longer than ν. -/
def Row.Over (x : Pair) (ν : ℝ) (y : Places ρ.m × Challenge) : Prop := ρ.admits y.1 y.2 ∧ ν < nu y.1 y.2 (real x)
/-- A good key. -/
def GoodKey (x : Pair) : Prop :=
  (∀ z < ρ.Z, share ρ (ρ.Over x (ρ.level z)) ≤ κ.p z) ∧ share ρ (ρ.Over x (ρ.level ρ.Z)) ≤ topRate ρ

/-- The premises on a row and the choices. -/
structure Fit : Prop where
  sizes : 1 ≤ ρ.ns ∧ ρ.ns ≤ ρ.K ∧ ρ.m ≤ 256 ∧ (ρ.L * ρ.L' : ℕ) ∣ 523776
  variances : 0 < ρ.V1 ∧ 0 < ρ.VB ∧ ρ.VB < ρ.VA
  /-- The constants N bound the normalisers, and a draw is kept often enough. -/
  coarse : ∀ x ∈ [(0, ρ.NA), (ρ.η, ρ.NA')], (∀ a, normaliser ρ.dA (ρ.VA - x.1 * ρ.VB) a ≤ x.2) ∧ 0.06 ≤ (16 * ρ.L / (q * x.2)) ^ 1536
  /-- This asks for m ≥ 1. -/
  fine : 0 < ρ.NB ∧ ∀ e ∈ [0, ρ.η], ∀ a, (1 + 1 / 2 ^ 20) * normaliser ρ.dB (ρ.fineVar e) a ^ (6 * ρ.m) ≤ ρ.NB ^ (6 * ρ.m)
  shares : (0 ≤ ρ.υ1 ∧ ρ.υ1 ≤ 1) ∧ (0 ≤ ρ.υ2 ∧ ρ.υ2 ≤ 1) ∧ 0 ≤ ρ.η ∧ (ρ.η = 0 → ρ.υ1 = 0 ∧ ρ.υ2 = 0) ∧ 0 < ρ.P ∧ 0 ≤ ρ.pool1 ∧ 0 ≤ ρ.pool2
  /-- On the grid, a piece stays one step wide after the factor of the test of norms, and wider than the rounding of Game 12 given the copy. -/
  pieces : 0 < ρ.σ1 ∧ 0 < ρ.σ2 ∧ 0 < ρ.χ ∧ 0 ≤ ρ.ϑ1 ∧ 0 ≤ ρ.ϑ2 ∧ if ρ.stock then
    ρ.σ1 ^ 2 = 20 / 3 ∧ ρ.σ2 ^ 2 = 20 / 3 ∧ ρ.υ1 = 0 ∧ ρ.υ2 = 0 ∧ ρ.ϑ1 = 0 ∧ ρ.ϑ2 = 0 else
    ∀ x ∈ [(ρ.σ1, ρ.ϑ1, ρ.pool1), (ρ.σ2, ρ.ϑ2, ρ.pool2)], 1 + 2 * x.2.1 * x.1 ^ 2 ≤ 2 ^ 20 * x.1 ^ 2 ∧ 1 / x.1 ^ 2 + x.2.2 < 2 ^ 18
  /-- The steps of the proof need a small ε₁, and 2^-30 serves. -/
  smoothing : (0 < κ.ζ ∧ κ.ζ < 1 ∧ κ.ζ ≤ 1 - ρ.η) ∧ (0 ≤ κ.ε ∧ κ.ε ≤ 1 / 2 ^ 30) ∧ (0 < κ.ζ' ∧ κ.ζ' < 1) ∧ 0 < κ.g0 ∧
    0 ≤ κ.δ ∧ mean (unif Mat) (fun A => ind ¬ Good ρ κ A) ≤ .ofReal κ.δ
  orders : 1 < ρ.M ∧ 2 ≤ κ.a ∧ 1 < κ.R ∧ 1 < κ.a0 ∧ 0 ≤ κ.Γ0 ∧ 0 ≤ κ.d0 ∧ κ.clip ρ.M (ρ.level ρ.Z) ≤ 1 / 2
  levels : 0 ≤ ρ.level 0 ∧ ∀ z < ρ.Z, ρ.level z ≤ ρ.level (z + 1) ∧ 0 < κ.p z ∧ κ.p z ≤ 1 ∧
    binomial ρ.nc (ρ.count z) (κ.p z) * min 1 (meanRate ρ (ρ.level z) / κ.p z) ≤ 1 / 2 ^ 130
  /-- A challenge that passes has weight 49 and lies under the peak, and an admitted pair has Ω ≤ Ω₀. -/
  passes : ∀ c, ρ.passes c → c ∈ Ball ∧ Peak ρ.P c
  admits : ∀ I c, ρ.admits I c → ρ.passes c ∧ Admissible I c
  /-- A piece that passes the check passes the test of norms, and has few hits at each level. A sample that ran out is a hit. -/
  check : ∀ x s, ρ.check x s → excess (ρ := ρ) (real x) ≤ 0 ∧ ∀ z < ρ.Z, #{i | ∀ y ∈ s i, ρ.Over x (ρ.level z) y} ≤ ρ.count z

variable {ρ} (D : Draws ρ)
/-- The Rényi divergence of order 2^14 of p from p' has a logarithm of at most l. -/
def Close {β : Type} (l : ℝ) (p p' : PMF β) : Prop := 0 ≤ l ∧ renyi (2 ^ 14) p p' ≤ .ofReal (exp ((2 ^ 14 - 1) * l))
/-- The test accepts with a chance in [min(1, e^θ) - d₀, min(1, e^θ)], and surely if θ ≥ 0. -/
def Accepts (d0 : ℝ) (accept : ℝ → PMF Bool) : Prop := ∀ θ, let r := (accept θ true).toReal
  min 1 (exp θ) - d0 ≤ r ∧ r ≤ min 1 (exp θ) ∧ (0 ≤ θ → r = 1)
/-- The premise on draws, read for a whole attempt. -/
structure Draws.Near : Prop where
  piece : Close κ.piece D.laws.piece ρ.piece
  nonce : ∀ A, Good ρ κ A → Close κ.nonce (D.laws.nonce A) (D.exact.nonce A)
  finer : ∀ A, Good ρ κ A → ∀ y ∈ (D.laws.nonce A).support, ∀ I, Close κ.finer (D.laws.finer A y I) (D.exact.finer A y I)
  accept : Accepts κ.d0 D.laws.accept
  /-- A sample runs out or meets E at least as often as a uniform pair meets E. -/
  pair : ∀ E, share ρ E ≤ (D.pair.toOuterMeasure {s | ∀ y ∈ s, E y}).toReal
end RimeCapped
