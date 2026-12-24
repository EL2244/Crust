import Refine.MoulinMajorityFull.Proof.ClaimStopsBound
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
open scoped ENNReal
variable {G : Setup} {α : Type}

def isSource : Point → Bool
  | .inr (.g l _) => decide (l = label "source")
  | _ => false
structure ProgFed.Sourced (P : ProgFed G α) (Inv : P.σ → Prop) (src : Move G → P.σ → (Fin 3 → Sixty) → List Point) : Prop where
  (reads : ∀ x u t, x.isOra = false → Inv t →
    Law.Calls (fun z => isSource z && !decide (z ∈ src x t u)) (P.step x u t) 0)
  (spread : ∀ x t z, isSource z = true →
    (PMF.uniformOfFintype (Fin 3 → Sixty)).toOuterMeasure {u | z ∈ src x t u} ≤ .ofReal (3 / 2 ^ 512))
end Refine.MoulinMajorityFull
