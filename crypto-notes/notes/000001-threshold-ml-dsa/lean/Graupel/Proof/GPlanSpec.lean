import Graupel.Proof.GPlanText
import Graupel.Proof.GateSpec
import Graupel.Proof.SignSpec
open Common Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Plan
open Finset Mldsa.LawG.VG
open Graupel.Proof.Sign (Caps Engine Constants Premises completes flags printed)
open Graupel.Proof.Gate (bounds Scale)
open Graupel.Rejection.Abstract (rho)

structure Windows (p : ℤ → ℝ) (c : ℝ) : Prop where
  scale : Scale c
  window : ∀ l < P4, ∀ s : ℤ, -bounds c 5 ≤ s / natScale → s / natScale ≤ bounds c 6 →
    |TestPlan.acceptedSum signingPlan p (TestPlan.uniformWeight _) l s - Real.exp (s / natScale) * TestPlan.acceptedMass signingPlan p l| ≤
      (bounds c 3 + bounds c 4 * |s / natScale|) * (Real.exp (s / natScale) * TestPlan.acceptedMass signingPlan p l)
  least : ∀ l < P4, c * (1 - bounds c 8) * refSum signingPlan (1 / natScale) l 0 signingPlan.low ≤ TestPlan.acceptedMass signingPlan p l
  most : ∀ l < P4, TestPlan.acceptedMass signingPlan p l ≤ c * (1 + bounds c 9) * refSum signingPlan (1 / natScale) l 0 signingPlan.low
  kept : ∀ l < P4, ∀ s : ℤ, 0 ≤ s → s ≤ bounds c 11 →
    c * (1 - bounds c 10) * refSum signingPlan (1 / natScale) l s signingPlan.floor ≤ keptSum signingPlan p (TestPlan.uniformWeight _) l s signingPlan.floor
  above : ∀ l < P4, ∀ s : ℤ, 0 ≤ s → s ≤ bounds c 11 → TestPlan.acceptedSum signingPlan p (TestPlan.uniformWeight _) l s ≤
    c * (1 + bounds c 12) * Real.exp (s / natScale) * refSum signingPlan (1 / natScale) l 0 signingPlan.low
structure Labels (p : ℤ → ℝ) {K : ℕ} (Z : Band K) (dS : Fin K → ℂ) (c : ℝ) : Prop where
  band : ∀ y : ℤ, |P4 * (∑ l, 1 / 2 ^ 12 * p (y - signingPlan.maskOf l - signingPlan.offset)) - 1 - Z.eval P4 (fun _ => 1) y| ≤ bounds c 13
  apart : ∀ k, ¬ (P4 : ℤ) ∣ Z.freq k
  damped : ∀ l : Fin P4, |Z.eval P4 dS l| ≤ bounds c 14
  sharp : ∀ v : ℝ, 0 ≤ v → v ≤ (1 - rho ^ 2) * natScale ^ 2 * (1 + bounds c 1) ^ 2 * shiftCap ^ 2 / rho ^ 2 →
    ∀ y : ℝ, |Z.eval P4 (fun k => dec P4 (Z.freq k) v) y| ≤ 3 / 2 ^ 35
  rest : ∀ b2 r : ℝ, 0 ≤ b2 → b2 ≤ shiftCap ^ 2 → |r| ≤ bounds c 2 → ∑ l : Fin P4, bandDensity signingPlan Z dS l *
    ((Z.eval P4 (fun k => Complex.exp (-(Complex.I * (bandAngle Z k * (natScale * (-(b2 / 2) - r)) : ℝ))) *
      Real.exp (-(bandAngle Z k ^ 2 * (natScale ^ 2 * (1 + tiltFit) ^ 2 * b2) / 2))) l - Z.eval P4 dS l) / (1 + Z.eval P4 dS l)) ^ 2 ≤
    bounds c 16 ^ 2
def Cert {K : ℕ} (Z : Band K) (dS : Fin K → ℂ) (c : ℝ) : Prop := Windows noiseChance c ∧ Labels noiseChance Z dS c

def Field (C : Caps) (E : Engine) (CG est : ℝ) : Prop :=
  ∀ s ∈ testedKey.support, ∀ γ ∈ (roundedGamma (E.centre s)).support, ∀ B, (completes C E (E.shot s γ)).chance B ≤
    CG * (completes C E (E.mock (E.rounding s γ))).chance B ^ (1 - 1 / 450 : ℝ) + est

def Bridge : Prop := ∀ (C : Caps) (E : Engine) (K : ℕ) (Z : Band K) dS c, C.tries ≤ 2 ^ 60 → Cert Z dS c →
  Field C (engine Z dS E) (2 ^ (0.115 : ℝ)) (2 ^ (-136.7 : ℝ))
def Printed : Prop := ∀ (C : Caps) (E : Engine) (K : ℕ) (Z : Band K) dS c, C.tries ≤ 2 ^ 60 → Cert Z dS c →
  let E' := engine Z dS E
  11 ≤ C.bits → (∀ a B, (Sign.flags E' ((roundedGamma a).map fun γ k => γ k - a k) C.tries).chance B ≤
    printed.eγ + printed.Fρ * (Sign.flags E' (gridGaussian C.bits) C.tries).chance B) →
  (∀ X, chance (E.main.secret.map E.key) X ≤ chance (unif GeneratorSeed) X + .ofReal printed.eK) →
  Premises C E' printed
def SamePlan : Prop := signingPlan.modulus = P4 ∧ signingPlan.maskBits = 12 ∧ signingPlan.offset = 7661000000 ∧ (∀ l, signingPlan.maskOf l = mask l) ∧
  ∀ (l : Fin P4) i, signingPlan.accepts l i = window i (rangeOf l)

end Graupel.Proof.Plan
