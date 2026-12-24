import Target.SignerStmt
import Sponge.SignerStmt
/-! The statement over the permutation, with SelfTargetMSIS in the standard form. -/
namespace MlDsa.Signer.Std
open Skel Sponge Target
variable (T : Turn) (F : Rat) {X : Type} (run : (St → St) → X → Exec) (off : X → Cmd → Nat)
def SecureP (a : Nat) (red : Nat → AdvP X → Nat → Red) : Prop :=
  BoundP run off a (fun m A g c => adv (red m A g) (Target.term T F zeta c (red m A g).toRed)) fun m A g c => Counted T c (red m A g).toRed
end MlDsa.Signer.Std
