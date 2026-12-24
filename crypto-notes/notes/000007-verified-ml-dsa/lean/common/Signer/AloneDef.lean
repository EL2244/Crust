import Signer.StandardDef
import Quant.Count.Base
/-! The quantum solver of SelfTargetMSIS with H alone: the spare oracle is a table that the solver draws. -/
namespace MlDsa.Signer
open Skel Skel.Q Classical Quant
open Problems (Y Mat Sb Sol succSTM bytesOf)
open Modular (Fq)
variable {G : Reg XQ Y} {α : Type}

/-- Points outside H are replaced by an input of H at which reg does not act. -/
def toH (p : XQ) : XQ := if (inH p).isSome then p else hpt (bytesOf (fun _ => 0 : Cnt.Key))
def onH (G : Reg XQ Y) : Reg XQ Y := { G with pt b := toH (G.pt b), pt_act := fun y b => by rw [G.pt_act] }
def Split.moved (S : Split G) : Split (onH G) := { S with p c := toH (S.p c), pt_join := fun c y => congrArg toH (S.pt_join c y) }
/-- Points outside H are answered from the table τ, which grows at classical queries. -/
noncomputable def own : QP (reg G) XQ Y α → Table XQ Y → QP (reg (onH G)) XQ Y α
  | .ret x, _ => .ret x
  | .ask p k, τ => if (inH p).isSome then .ask p fun y => own (k y) τ else .coin (lazy (FinSum.univ Y) τ p) fun r => own (k r.1) r.2
  | .coin d k, τ => .coin d fun b => own (k b) τ
  | .meas I k, τ => .meas ⟨I.l, I.M, I.le⟩ fun o => own (k o) τ
  | .qry u k, τ => .meas (perm fun b => if (inH (G.pt b)).isSome then b else (reg G).act (over (u ++ τ) (fun _ => G.y0) (G.pt b)) b)
      fun _ => .qry u (own k τ)
noncomputable def Split.alone (S : Split G) (T : QP (reg G) XQ Y α) : QP S.moved.wide XQ Y α :=
  .coin (fill (FinSum.univ Y) G.pts []) fun τ => S.moved.standard (own T τ)
noncomputable def Split.solver (S : Split G) (solve : Sb → Mat → List Fq → QP (reg G) XQ Y Sol) : Quant.QRed where
  X := XQ
  inH := inH
  R := S.moved.wide
  dist _ _ := .ret false
  solve sb M t := S.alone (solve sb M t)

/-- B' asks and calls H alone, writes no entries over it, solves as often as B, and asks no more queries. -/
def Alone (B B' : Quant.QRed) : Prop :=
  (∀ b, (B'.inH (B'.R.pt b)).isSome) ∧ succSTM B'.den.solve = succSTM B.den.solve ∧ ∀ sb M t,
    Plain (B'.solve sb M t) ∧ QAsks (fun p => (B'.inH p).isSome) (B'.solve sb M t) ∧
      ∀ c, (B.solve sb M t).Budget (fun _ => 1) 1 c → (B'.solve sb M t).Budget (fun _ => 1) 1 c
end MlDsa.Signer
