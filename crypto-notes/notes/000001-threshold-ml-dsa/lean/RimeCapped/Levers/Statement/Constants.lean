import RimeCapped.Levers.Statement.Laws
import RimeCapped.Statement.Constants
/-! # The constants of the bound, and its premises

The free choices (Choice), the costs of a flag and of a release, and ψ are those of RimeCapped/Statement/Constants. -/
noncomputable section
namespace RimeCapped.Levers
open Classical Finset Function MeasureTheory ProbabilityTheory Real Common Levers.Row
open Smoothing (epsM barA dualVar)
variable (ρ : Row) (κ : Choice)

/-- The dual sum at ζ₁ Σ(I), with V₁° and V_W, is at most ε₁ for each set I. -/
def Good (A : Mat) : Prop := ∀ I : ρ.Places,
  epsM (barA A) (Sum.elim (fun i => dualVar (κ.ζ * ρ.var1 (finProdFinEquiv i))) fun p => dualVar (κ.ζ * var I (finProdFinEquiv p))) ≤ κ.ε
/-- The fit challenges of weight 49, and their share p_fit. -/
def fits : Finset Challenge := {c ∈ Ball | ρ.Fits c}
def fitShare : ℝ := #(fits ρ) / #Ball
/-- The values of H at the inputs of 48 bytes are balanced, and at least the share (1 - 2^-74) p_fit of them gives a fit challenge. -/
def Even (g : Seed → Out) : Prop :=
  Balanced g ∧ (1 - 1 / 2 ^ 74) * fitShare ρ ≤ ((unif Seed).toOuterMeasure {x | ρ.Fits (sampleInBall (g x))}).toReal
/-- J p_ok, where p_ok is the chance that the scores of uniform values on the scored rows sum to at most S₀. -/
def offers : ℝ := ρ.J * ((unif ρ.Low).toOuterMeasure {b | ∑ p : Place with Scored ρ.centred p.divNat, ρ.score (b p).val ≤ ρ.S0}).toReal
/-- Λ. The second term has the factor g/k, and 1 + 2^-72 for 1 + 2^-74. -/
def loss : ℝ := ρ.Q * κ.Γ0 + ρ.g / ρ.k * (1 + 1 / 2 ^ 72) * (ρ.Qa * offers ρ / κ.R) *
  (κ.psi ρ.M (ρ.level 0) + ∑ z ∈ range ρ.Z, κ.p z * (κ.psi ρ.M (ρ.level (z + 1)) - κ.psi ρ.M (ρ.level z))) + 2 ^ 24 * κ.a * ρ.Qa * (κ.e1 - 1)
/-- The share of the pairs of a set I and a fit challenge c for which (I, c') meets E. -/
def share (E : ρ.Places × Challenge → Prop) : ℝ := #{y ∈ univ ×ˢ fits ρ | E (y.1, y.2 - ρ.fixed)} / (Fintype.card ρ.Places * #(fits ρ))
def meanRate (ν : ℝ) : ℝ := 2 * exp (ρ.Ω0 - ρ.χ * ν ^ 2)
def topRate : ℝ := 2 ^ 130 * meanRate ρ (ρ.level ρ.Z)
def Row.Over (x : Pair) (ν : ℝ) (y : ρ.Places × Challenge) : Prop := ρ.admits y.1 y.2 ∧ ν < nu y.1 y.2 (real x)
def GoodKey (x : Pair) : Prop :=
  (∀ z < ρ.Z, share ρ (ρ.Over x (ρ.level z)) ≤ κ.p z) ∧ share ρ (ρ.Over x (ρ.level ρ.Z)) ≤ topRate ρ

/-- The premises on a row and the choices. Nothing is asked of Off or of the score of candidates. The share p_fit asks that c° has at most three coefficients ±1 and no others. -/
structure Fit : Prop where
  sizes : 1 ≤ ρ.ns ∧ ρ.ns ≤ ρ.K ∧ ρ.m ≤ 256 ∧ (ρ.L * ρ.L' : ℕ) ∣ 523776 ∧ (ρ.L0 : ℕ) ∣ 523776
  variances : (0 < ρ.V0 ∧ ρ.V0 ≤ ρ.V1) ∧ 0 < ρ.VB ∧ ρ.VB < ρ.VA ∧ ρ.VA ≤ ρ.VW
  /-- The constants N bound the normalisers of both coarse grids, and the floor of 0.06 holds for their product. -/
  coarse : ∀ x ∈ [(0, ρ.Ns), (ρ.η, ρ.Ns')], (∀ p a, normaliser (ρ.dA p) (ρ.byRow ρ.VA ρ.VW p - x.1 * ρ.VB) a ≤ x.2 p) ∧
    0.06 ≤ ∏ p, 16 * ρ.Ls p / (q * x.2 p)
  /-- This asks for m ≥ 1. -/
  fine : 0 < ρ.NB ∧ ∀ e ∈ [0, ρ.η], ∀ a, (1 + 1 / 2 ^ 20) * normaliser ρ.dB (ρ.fineVar e) a ^ ρ.nR ≤ ρ.NB ^ ρ.nR
  shares : (0 ≤ ρ.υ1 ∧ ρ.υ1 ≤ 1) ∧ (0 ≤ ρ.υ2 ∧ ρ.υ2 ≤ 1) ∧ 0 ≤ ρ.η ∧ (ρ.η = 0 → ρ.υ1 = 0 ∧ ρ.υ2 = 0) ∧ 0 < ρ.P ∧ 0 ≤ ρ.pool1 ∧ 0 ≤ ρ.pool2
  pieces : 0 < ρ.σ1 ∧ 0 < ρ.σ2 ∧ 0 < ρ.χ ∧ 0 ≤ ρ.ϑ1 ∧ 0 ≤ ρ.ϑ2 ∧ if ρ.stock then
    ρ.σ1 ^ 2 = 20 / 3 ∧ ρ.σ2 ^ 2 = 20 / 3 ∧ ρ.υ1 = 0 ∧ ρ.υ2 = 0 ∧ ρ.ϑ1 = 0 ∧ ρ.ϑ2 = 0 else
    ∀ x ∈ [(ρ.σ1, ρ.ϑ1, ρ.pool1), (ρ.σ2, ρ.ϑ2, ρ.pool2)], 1 + 2 * x.2.1 * x.1 ^ 2 ≤ 2 ^ 20 * x.1 ^ 2 ∧ 1 / x.1 ^ 2 + x.2.2 < 2 ^ 18
  smoothing : (0 < κ.ζ ∧ κ.ζ < 1 ∧ κ.ζ ≤ 1 - ρ.η) ∧ (0 ≤ κ.ε ∧ κ.ε ≤ 1 / 2 ^ 30) ∧ (0 < κ.ζ' ∧ κ.ζ' < 1) ∧ 0 < κ.g0 ∧
    0 ≤ κ.δ ∧ mean (unif Mat) (fun A => ind ¬ Good ρ κ A) ≤ .ofReal κ.δ
  orders : 1 < ρ.M ∧ 2 ≤ κ.a ∧ 1 < κ.R ∧ 1 < κ.a0 ∧ 0 ≤ κ.Γ0 ∧ 0 ≤ κ.d0 ∧ κ.clip ρ.M (ρ.level ρ.Z) ≤ 1 / 2
  levels : 0 ≤ ρ.level 0 ∧ ∀ z < ρ.Z, ρ.level z ≤ ρ.level (z + 1) ∧ 0 < κ.p z ∧ κ.p z ≤ 1 ∧
    binomial ρ.nc (ρ.count z) (κ.p z) * min 1 (meanRate ρ (ρ.level z) / κ.p z) ≤ 1 / 2 ^ 130
  /-- The candidates of an attempt are distinct, and agree off I. -/
  moves : ∀ I a, Injective (ρ.moves I a) ∧ ∀ n, ∀ p ∉ I.1, ρ.moves I a n p = 0
  /-- k ≤ g ≤ 2^12, g/k ≤ M, k (M - 1) > 1 if k < g, and p_fit ≥ 2^-11. -/
  pick : ρ.k ≤ ρ.g ∧ (ρ.g : ℕ) ≤ 2 ^ 12 ∧ ρ.g / ρ.k ≤ ρ.M ∧ (ρ.k < ρ.g → 1 < ρ.k * (ρ.M - 1)) ∧ 1 / 2 ^ 11 ≤ fitShare ρ
  /-- A fit challenge has weight 49 and its c' lies under the peak, and an admitted pair has Ω ≤ Ω₀. -/
  passes : ∀ c, ρ.Fits c → c ∈ Ball ∧ Peak ρ.P (c - ρ.fixed)
  admits : ∀ I c, ρ.admits I c → Admissible I c
  check : ∀ x s, ρ.check x s → excess (ρ := ρ) (real x) ≤ 0 ∧ ∀ z < ρ.Z, #{i | ∀ y ∈ s i, ρ.Over x (ρ.level z) y} ≤ ρ.count z

variable {ρ} (D : Draws ρ)
/-- The premise on draws, read for a whole attempt. -/
structure Draws.Near : Prop where
  piece : Close κ.piece D.laws.piece ρ.piece
  nonce : ∀ A, Good ρ κ A → Close κ.nonce (D.laws.nonce A) (D.exact.nonce A)
  finer : ∀ A, Good ρ κ A → ∀ y ∈ (D.laws.nonce A).support, ∀ I, Close κ.finer (D.laws.finer A y I) (D.exact.finer A y I)
  accept : Accepts κ.d0 D.laws.accept
  /-- A sample runs out or meets E at least as often as a uniform set with a uniform fit challenge does. -/
  pair : ∀ E, share ρ E ≤ (D.pair.toOuterMeasure {s | ∀ y ∈ s, E y}).toReal
end RimeCapped.Levers
