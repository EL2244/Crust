import Rime.Model.Rows
import Rime.Proof.Box.Numbers
/-! # Rime: the figures of rejection as formulas

These are the numbers that Rime.Core.Figures asks for, as formulas in the parameters of a row. HoldsMasked and
HoldsOpen say that each row meets them. -/
open Rime.Lemmas.GaussianHints
noncomputable section
namespace Rime.Constants
open Real MeasureTheory ProbabilityTheory
open Rime.Lemmas.GaussianHints (mP gP dBar yOf)
/-- What the figures read of a row: the variance V, Z, the integer Z ln M (L), and nom, tilt (lam) and off of the key
check. -/
structure Shape where (V Z L nom lam : ℕ) (off : ℤ)
/-- The shape of a row. -/
def ofRow (ρ : Row) : Shape := ⟨ρ.V, ρ.Z, ρ.lnMZ, ρ.nom, ρ.tilt, ρ.off⟩
def ofPlace (ℓ : Line) (P : Place) : Shape := ⟨P.V, P.Z, P.lnMZ, P.nom, ℓ.tilt, ℓ.off⟩
/-- The smoothing error 2^-110 of a good matrix. -/
def eps : ℝ := 2 ^ (-110 : ℤ)
/-- The factor by which the image of a nonce may differ from uniform under a good matrix. -/
def ec : ℝ := (1 + eps) / (1 - eps)
namespace Shape
variable (s : Shape)
/-- The rejection constant M. -/
def M : ℝ := exp (s.L / s.Z)
/-- The smoothing deviation 1,183 over the deviation of a nonce. -/
def ω : ℝ := 1183 / √s.V
/-- A cap on the energy, in units of nom, for a share that passes the key check and a challenge that passes the filter. -/
def XE : ℝ := let m : ℝ := -s.off / (s.lam * 2 ^ 30); m + 64 / 336 * (4 - m) + 1 / 2 ^ 20
/-- The length of the shift, in deviations of a nonce, at the energy Q. -/
def b (Q : ℝ) : ℝ := √(2 * Q / s.Z)
/-- This length at the cap on the energy. -/
def bmax : ℝ := s.b (s.XE * s.nom)
/-- dBar at the largest length, for a test that errs by at most d0. -/
def dbar (d0 : ℝ) : ℝ := dBar eps s.ω s.M d0 s.bmax
/-- The largest value, over energies X nom up to the cap, of gP at the length for that energy times exp(- tilt X). -/
def env (a : ℝ) : ℝ := ⨆ X : Set.Icc 0 s.XE, gP s.ω a s.M (s.b (X * s.nom)) * exp (-(s.lam * X))
/-- A bound on the mean of gP over the pick among eight challenges, from the key check. -/
def gbar (a : ℝ) : ℝ := 8 * ec * (1 + 2 ^ (-74 : ℤ)) * exp (1 / 2 ^ 13 - s.off / 2 ^ 30) * s.env a
end Shape

/-- A bound, 2^-58, on the error of the accept test of the masked form against exact rejection. -/
def dMasked : ℝ := 2 ^ (-58 : ℤ)
/-- The cost of one accept bit: its Rényi moment of order a against a coin of bias 1 / M is at most 1 plus this. -/
def fF (s : Shape) (a : ℝ) : ℝ := Lemmas.GaussianHints.fF eps s.ω a s.M dMasked s.bmax
/-- The cost of one accepted response at the length b: the Rényi moment of order a of an accepted nonce against the
Gaussian around - c s, on the same coset, is at most 1 plus this. -/
def fR (s : Shape) (a b : ℝ) : ℝ := Lemmas.GaussianHints.fR eps s.ω a s.M dMasked b
/-- M times this bounds the mean of that cost over the pick. -/
def gb (s : Shape) (a : ℝ) : ℝ := exp (2 * a * s.dbar dMasked) * (s.gbar a + a ^ 2 * dMasked ^ 2 * (ec * s.M * exp (s.bmax ^ 2) / 2))

def put (φ μ B : ℝ) : ℝ := ∫ z, max (φ - exp (μ - B * z)) 0 ∂gaussianReal 0 1
def call (φ μ B : ℝ) : ℝ := ∫ z, max (φ * exp (μ - B * z) - 1) 0 ∂gaussianReal 0 1
def phi (P : Place) : ℝ := P.Phi / 2 ^ 64
def bf (P : Place) : ℝ := √(2 * P.Qb / P.Z)
def delta0 (P : Place) : ℝ := put (phi P) (-bf P ^ 2 / 2 - P.lnMZ / P.Z) (bf P)
def dOpen (P : Place) : ℝ := let B := bf P * √(1 + 2 ^ (-54 : ℤ)); let z := (1 + bf P) / (2 ^ 32 * P.Z)
  (1 + 2 ^ (-100 : ℤ)) * max (put (phi P) (-z - B ^ 2 / 2) B) (call (phi P + 2 ^ (-88 : ℤ)) (-B ^ 2 / 2) B) + z + 2 ^ (-62 : ℤ)
def eta : ℝ := 2 ^ (-59 : ℤ)
def fF3 (ℓ : Line) (P : Place) (a : ℝ) : ℝ :=
  let s := ofPlace ℓ P; let y := yOf eps s.ω s.M (dOpen P) s.bmax; let qe := 1 - 1 / s.M - delta0 P
  a ^ 2 / 2 * exp (a * max y (max (eta / delta0 P) ((y / s.M + eta) / qe))) *
    (y ^ 2 / s.M + eta ^ 2 / delta0 P + (y / s.M + eta) ^ 2 / qe)
def gb3 (ℓ : Line) (P : Place) (a : ℝ) : ℝ := let s := ofPlace ℓ P; let d := dOpen P
  exp (2 * a * s.dbar d) * (s.gbar a + a ^ 2 * d * (ec * (mP s.ω s.M s.bmax + d * (s.M * exp (s.bmax ^ 2) / 2 + 1 / s.M))))

/-- A bound on the Rényi divergence of order 16,384 of the sampler's vector of 2,816 values, given that the draw does not
fail, from its exact law. It holds at the variances that the rows use. -/
def vector : ℝ := 2816 * 2 ^ (-92.43 : ℝ) + 2 ^ (-118.1 : ℝ)
def mask : ℝ := 1280 * 2 ^ (-105.1 : ℝ)
def void : ℝ := 2 ^ (-120 : ℤ)
/-- A bound on the probability that a uniform matrix is not good. -/
def deltaA : ℝ := 2 ^ (-219 : ℤ)
/-- A bound on the probability that a uniform table is not even. -/
def deltaE : ℝ := 2 ^ (-250 : ℤ)
/-- A lower bound on the chance that the pick among eight challenges succeeds. -/
def p0 : ℝ := 0.988
/-- A bound on the chance that one of the eight candidates from a uniform commitment has given high bits. -/
def cell : ℝ := 2 ^ (-2000 : ℤ)

def most (ℓ : Line) (f : Place → ℝ) : ℝ := (ℓ.places.map f).foldr max 0
def figMasked (ρ : Row) (a : ℝ) : Core.Figures :=
  ⟨Good, EvenTable, a, ec, deltaA, deltaE, p0, cell, vector, vector, fF (ofRow ρ) a, (ofRow ρ).M * gb (ofRow ρ) a⟩
def figOpen (ℓ : Line) (a : ℝ) : Core.Figures :=
  ⟨Good, EvenTable, a, ec, deltaA, deltaE, p0, cell, vector, vector, most ℓ (fF3 ℓ · a), most ℓ fun P =>
    let s := ofPlace ℓ P; (1 + yOf eps s.ω s.M (dOpen P) s.bmax) ^ a * gb3 ℓ P a⟩
def leastM (ℓ : Line) : ℝ := (most ℓ fun P => (Core.placeM P)⁻¹)⁻¹
def HoldsMasked : Prop := ∀ ρ ∈ rows, ∀ a, 2 ≤ a → (figMasked ρ a).HoldsMasked ρ (ec - 1) (fR (ofRow ρ) a (ofRow ρ).bmax)
def HoldsOpen : Prop := ∀ ℓ ∈ lines, ∀ a, 2 ≤ a →
  (figOpen ℓ a).HoldsOpen ℓ vector (leastM ℓ) fun P => delta0 P / (1 - 1 / Core.placeM P)
end Rime.Constants
