import Potluck.Spec.SingleStatement
import Faest.Proof.ProbSim
/-! The games of the single-signer proof. -/
namespace Faest.Single
open Prog hiding pure bind
variable (C : Ctx) {τ : Type}

def SignerQ.isRO {C : Ctx} (t : Tag) : SignerQ C τ → Bool | .ro q => q.tag = t | _ => false
def SignerQ.isPre {C : Ctx} : SignerQ C τ → Bool | .pre => true | _ => false
def SignerQ.isFin {C : Ctx} : SignerQ C τ → Bool | .fin _ _ => true | _ => false

/-- The real signer, without `H₃` and `H₇`. -/
def realSigner (k : C.Key) (pk : PK C.P) : (q : SignerQ C C.Presig) → Prog C.O ((SignerSig C C.Presig).R q)
  | .ro q => ask (S := C.O) q
  | .pre => (C.freshPresig k pk).bind fun p => .pure (p.pub, p)
  | .fin p mu => (C.finish p mu).bind fun σ => .pure (p.a, σ)

def realPlay (strong : Bool) (A : C.PreForger) (k : C.Key) (pk : PK C.P) : Prog C.O (Outcome C) :=
  (play C C.Presig strong A pk).lift (realSigner C k pk)

/-- The run of `treeAdv` in the world `g`. -/
def treePlay (g : (q : C.TreeQ) → Prog C.O (C.TreeSig.R q)) (strong : Bool) (A : C.PreForger) (k : C.Key)
    (pk : PK C.P) : Prog C.O (Outcome C × SimSt C) :=
  (play C (Token C) strong A pk).simulate
    (simSigner C (ask (S := C.O)) (fun lbl δ => g (.tree lbl δ)) (treeDraft C k pk) pk) ({}, [])

/-- The game without the key. -/
def simPlay (strong : Bool) (A : C.PreForger) (pk : PK C.P) : Prog C.O (Outcome C × SimSt C) :=
  (play C (Token C) strong A pk).simulate
    (simSigner C (ask (S := C.O)) (fun lbl δ => C.sprAnswer (.new lbl δ)) (simDraft C pk) pk) ({}, [])

/-- Seven presignatures share an IV. -/
def Crowded (s : SimSt C) : Prop := ∃ v, 7 ≤ (s.2.map (·.iv)).count v

end Faest.Single
