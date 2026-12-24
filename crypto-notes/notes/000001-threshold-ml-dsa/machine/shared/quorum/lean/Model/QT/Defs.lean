import Model.QM.Game
import Model.SK.Given
namespace E2E.QT
open MM Fields Classical Skel Skel.Q E2E.RO E2E.QM
variable {K : Kem1} {R : HReg}

/-- Classical calls of H through the interface of the game. -/
def liftR {α : Type} : Prog Bytes Y α → Prog (RCmd K) (RAns K) α
  | .ret x => .ret x
  | .ask x k => .ask (.hash x) fun a => match a with | .y y => liftR (k y) | _ => Prog.fail
  | .coin d k => .coin d fun b => liftR (k b)
abbrev QRAdv (R : HReg) (K : Kem1) (α : Type) := Env → QP R (RCmd K) (RAns K) α
noncomputable def QRAdv.den {α : Type} (A : QRAdv R K α) : RAdv K α := fun E => (A E).den liftR

/-- The part of the bound that belongs to keys and runs: e is the success of the solvers. -/
def keyPart (cap : Caps) (κ a e : Rat) (u qH qM : Nat) : Rat :=
  cap.kg * (κ * (e + coll cap.blk u (qH + 600 * qM) (2 ^ 18 * qM)) + a) + cap.run * (1 / 2 ^ 384)

def Solvers (B : QForger R) (n : Nat) : Prop :=
  ∀ E M t, (mlweQ B E M t).Budget (fun _ => 1) 1 n ∧ (stmQ B E M t).Budget (fun _ => 1) 1 n

end E2E.QT
