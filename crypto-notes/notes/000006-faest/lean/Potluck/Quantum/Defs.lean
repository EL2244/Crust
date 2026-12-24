import Potluck.Spec.QuantumReductions
import Faest.QProof.Run
import Faest.Proof.CtxOK
/-! The intermediate games of the quantum proof. -/
namespace Faest.Quantum
open Prog hiding pure bind
variable (C : Ctx)

/-- Games 1 (`fresh = false`) and 2 (`fresh = true`), for a given key. -/
def advance (fresh strong : Bool) (A : C.QPreForger) (qp : Nat) (k : C.Key) (pk : PK C.P) : QProg C.O C.P.M A.d Bool :=
  (QProg.ofProg (vec (C.freshPresig k pk) qp)).bind fun ps => play C strong A pk (ps.toList.map (session C fresh))

def gameAdvance (fresh strong : Bool) (A : C.QPreForger) (qp : Nat) : QProg C.O C.P.M A.d Bool :=
  (QProg.ofProg C.keyGen).bind fun kp => advance C fresh strong A qp kp.1 kp.2

/-- Game 6 on a public key without a valid key. -/
def gameNoKey (strong : Bool) (A : C.QPreForger) (qp : Nat) (pk : PK C.P) : QProg C.O C.P.M A.d Bool :=
  (QProg.ofProg (vec ((simToken C pk).lift C.sprAnswer) qp)).bind fun ts => play C strong A pk (ts.toList.map (fixed C ·.1))

/-- The paper's `P_∅`. -/
noncomputable def pNoKey (strong : Bool) (A : C.QPreForger) (qp : Nat) : Rat :=
  avg fun x => avg fun y => ind (∀ k, C.validKey ⟨x, y⟩ k = false) * probQROM (gameNoKey C strong A qp ⟨x, y⟩)

end Faest.Quantum
