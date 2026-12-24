import Graupel.Proof.GPlanSpec
open Common Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Gamma
open Mldsa.LawG.VG
open Graupel (chance)
open Graupel.Proof.Sign (Caps Engine Premises flags printed)
open Graupel.Proof.Plan (engine Cert)

def Field (C : Caps) (E : Engine) (e F : ℝ) : Prop := ∀ a B,
  (Sign.flags E ((roundedGamma a).map fun γ k => γ k - a k) C.tries).chance B ≤ e + F * (Sign.flags E (gridGaussian C.bits) C.tries).chance B

def Factor : Prop := ∀ (C : Caps) (E : Engine), C.tries ≤ 2 ^ 60 → 11 ≤ C.bits → (∀ l, E.g l ≤ 2 / 3) →
  Field C E 0 (2 ^ (0.0001 : ℝ))
def Capped : Prop := ∀ (E : Engine) (K : ℕ) (Z : Band K) dS c, Cert Z dS c →
  ∀ l, 0 < (engine Z dS E).g l ∧ (engine Z dS E).g l ≤ 0.5675
def Planned : Prop := ∀ (C : Caps) (E : Engine) (K : ℕ) (Z : Band K) dS c, C.tries ≤ 2 ^ 60 → 11 ≤ C.bits → Cert Z dS c →
  Field C (engine Z dS E) printed.eγ printed.Fρ
def Printed : Prop := ∀ (C : Caps) (E : Engine) (K : ℕ) (Z : Band K) dS c, C.tries ≤ 2 ^ 60 → 11 ≤ C.bits → Cert Z dS c →
  (∀ X, chance (E.main.secret.map E.key) X ≤ chance (unif GeneratorSeed) X + .ofReal printed.eK) →
  Premises C (engine Z dS E) printed

end Graupel.Proof.Gamma
