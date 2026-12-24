import Signer.ComplexDef
import Target.RedDef
/-! The step to one oracle for solvers with real amplitudes: the reduction of RedDef. -/
namespace MlDsa.Target.Real
open Skel Skel.Q Skel.QL Classical Quant
open Problems (Y)
open Sig.Real (ofRat)
variable {J : Type} [FinSum.FinT J] [Nonempty J]

section
variable {X K α β : Type} (hot : K → Option Pt) (key : X → K) (R : Reg X Y)
/-- The instrument I acts on the registers of R, if this is an instrument. -/
noncomputable def wide (I : InsR R β) : InsR (reg hot key R) β :=
  let M := fun o (b b' : (reg hot key R).B) => if b'.2 = b.2 then I.M o b.1 b'.1 else 0
  if h : ∀ v, rsum I.l (fun o => nrmR _ (appR _ (M o) v)) ≤ nrmR _ v then ⟨I.l, M, h⟩ else ⟨[], M, fun v => nrmR_nn v⟩
noncomputable def compile (P : Plan J) : RP R X Y α → Table K (Aux J) → RP (reg hot key R) Pt Ball α
  | .ret x, _ => .ret x
  | .ask p k, τ => (RP.ofProg (step hot P τ (key p))).bind fun r => compile P (k r.1) r.2
  | .coin d k, τ => .coin d fun b => compile P (k b) τ
  | .meas I k, τ => .meas (wide hot key R I) fun o => compile P (k o) τ
  | .qry u k, τ => (toReal (Target.compile hot key R P (.qry u (.ret ())) τ)).bind fun _ => compile P k τ
end
noncomputable def reduce (D : Dist (Maps J)) (B : Signer.RRed) (A : Wide) :
    RP (reg hotOf (keyOf B.inH) B.R) Pt Ball ((Nat → Int) × Octets) :=
  .coin (planLaw D) fun P => .coin (fill (FinSum.univ (Aux J)) (B.R.pts.map (keyOf B.inH)) []) fun τ =>
    (compile hotOf (keyOf B.inH) B.R P (B.solve P.table (left A) (right A)) τ).bind fun x => .ofProg (finish x)
/-- TightQ for real amplitudes. -/
def Tight (F : Rat) {R : Signer.RRed → Reg Pt Ball} (red : ∀ B, Wide → RP (R B) Pt Ball ((Nat → Int) × Octets)) : Prop :=
  ∀ (B : Signer.RRed) q, (∀ sb M t, (B.solve sb M t).Budget (fun _ => 1) 1 q) →
    B.stm ≤ ofRat F * realVal (succ zeta) id (red B) + ofRat (lossQ q) ∧ ∀ A, (red B A).Budget (fun _ => 1) 1 (2 * q + 1)
end MlDsa.Target.Real
