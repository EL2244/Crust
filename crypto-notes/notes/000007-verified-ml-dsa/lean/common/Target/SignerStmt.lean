import Target.Counted
import Signer.Stmt
/-! The security statements, with SelfTargetMSIS in the standard form. -/
namespace MlDsa.Signer.Std
open Skel Skel.Q Classical Target
open Problems (Y advMLWE)
variable (T : Turn) (U : Quant.QRed → Solver) (F : Rat) {X : Type} (run : X → Exec) (off : X → Cmd → Nat)

/-- The advantages, where e is the term of SelfTargetMSIS. -/
noncomputable def adv (B : Red) (e : Rat) (strong : Bool) : Rat := advMLWE B.dist + e + if strong then succMSIS B.short else 0
def Secure (red : Prog (Cmd × X) Ans Forgery → Nat → Red) : Prop :=
  Bound run off (fun A g c => adv (red A g) (term T F zeta c (red A g).toRed)) fun A g c => Counted T c (red A g).toRed
def SecureQ (red : ∀ G : Reg XQ Y, QP G (Cmd × X) Ans Forgery → Nat → QRed) : Prop :=
  BoundQ run off (fun G A g c => adv (red G A g).den (termQ U F zeta c (red G A g).toQRed)) fun G A g c =>
    CountedQ U c (red G A g).toQRed ∧ ∀ M, ((red G A g).short M).Budget (fun _ => 1) 1 c
end MlDsa.Signer.Std
