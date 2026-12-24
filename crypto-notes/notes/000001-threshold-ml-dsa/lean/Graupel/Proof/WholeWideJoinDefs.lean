import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Graupel.Proof.UpPadSpec
import Graupel.Proof.WeightsSpec
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Circuit.Base1Graupel
noncomputable section
namespace Graupel.Proof.Whole.Wide
open Classical Finset Function Common Graupel.Proof.Up
open Graupel.Proof.Sign (Engine Top Caps Name raised)
variable {E : Engine} {C : Caps}

namespace Ground
def Firm (ℓ : Commit.State (seals C E)) (st : Stem) (c : Dig) : Prop :=
  ¬ ℓ.Waits st c ∧ ((st, c) ∈ ℓ.named ∨ ∃ h y, ℓ.stage h = .opened st (c, y))

end Ground
end Graupel.Proof.Whole.Wide
