import Graupel.Proof.GPlanText
import Graupel.Proof.SignSpec
import Graupel.Witness.Lemmas
open Common Graupel.Rejection Graupel.Witness
noncomputable section
namespace Graupel.Proof.Plan.Wit
open Finset
open Graupel.Proof.Sign (Caps Engine completes)
open Graupel.Rejection (Outcome)
open Graupel.Rejection.Abstract (rho)

def once (c : Challenge) : Prog Call Call.Reply Bool :=
  .ask (.inl 0) fun _ => .ask (.inr (request c 0)) fun r => .ret (bit r == some true)
def Reached : Prop := ∃ s ∈ testedKey.support, ∃ γ ∈ (roundedGamma (gammaCentre s)).support, ∃ c, GoodChallenge c ∧
  ∀ (C : Caps) (E : Engine) K (Z : Band K) dS b, 0 < C.blocks → 2 ≤ C.tries →
    0 < (completes C (engine Z dS E) ((engine Z dS E).shot s γ)).chance fun _ => twice c b
def opened (E : Engine) : Engine := { E with gate := fun b k c s γ => ((E.gate b k c s γ).1, fun _ => true) }

end Graupel.Proof.Plan.Wit
