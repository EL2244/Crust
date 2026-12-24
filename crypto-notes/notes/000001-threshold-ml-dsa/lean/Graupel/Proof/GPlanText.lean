import Graupel.Statement.Reductions.Engine
open Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Plan
open Classical Finset
open Graupel.Proof.Sign (Engine)
open Graupel (Site)

variable {K : ℕ} (Z : Band K) (dS : Fin K → ℂ)
def engine (E : Engine) : Engine :=
  { E with Val := ℤ × ℤ, maps := stepMaps, nonce, gate := rejectionTest, centre := gammaCentre, P0 := bandDistribution Z dS
           g := fun l => TestPlan.acceptedMass signingPlan noiseChance l / bandDensity signingPlan Z dS l }
end Graupel.Proof.Plan
