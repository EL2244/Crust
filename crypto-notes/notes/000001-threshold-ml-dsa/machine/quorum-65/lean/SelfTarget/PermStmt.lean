import SelfTarget.OneOracle
import SelfTarget.Still
/-! A second form: the solver of the form with two oracles uses the table of SampleInBall at most u times. -/
namespace Threshold.Target
open Skel Skel.Q Quant
open E2E (Y Mat Sb Sol succSTM)

def lossU (q u : Nat) : Rat := (q + 2) / 2 ^ 400 + (u + 1) * u / 2 ^ 385
def TightU (F : Rat) (red : (Sb → Mat → List Fields.Fq → Prog Bytes Y Sol) → Wide → Prog Pt Ball ((Nat → Int) × Octets)) : Prop :=
  ∀ B q u, (∀ sb M t, (B sb M t).Budget (fun _ => 1) q) → (∀ M t, Uses u fun sb => (.ofProg (B sb M t) : QP still Bytes Y Sol)) →
    succSTM B ≤ F * succ zeta (red B) + lossU q u ∧ ∀ A, (red B A).Budget (fun _ => 1) (q + 1)
end Threshold.Target
