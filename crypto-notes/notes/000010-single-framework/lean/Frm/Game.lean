import Frm.Prog
namespace Frm
open Skel Comp Classical
variable {Pt Pb In HX HY K Out A C : Type}

def note (l : List (Appr Pt In)) (q : SH Pt In HX ⊕ A) : Prog (SH Pt In HX ⊕ A) (SB Pb HY ⊕ C) ((SB Pb HY ⊕ C) × List (Appr Pt In)) :=
  .ask q fun a => .ret (a, match q with | .inl (.approve x) => x :: l | _ => l)
def viaHash {α : Type} : Prog HX HY α → Prog (SH Pt In HX ⊕ A) (SB Pb HY ⊕ C) α
  | .ret x => .ret x
  | .ask x k => .ask (.inl (.hash x)) fun a => match a with | .inl (.y y) => viaHash (k y) | _ => Prog.fail
  | .coin d k => .coin d fun b => viaHash (k b)
/-- T names a party, a message and a signature. It wins if the party has output a key, the verifier accepts, and the message
was not signed. -/
noncomputable def game (P : Pol Pt) (once : Bool) (vf : Pb → In → Out → Prog HX HY Bool)
    (T : Prog (SH Pt In HX ⊕ A) (SB Pb HY ⊕ C) (Pt × In × Out)) : Prog (SH Pt In HX ⊕ A) (SB Pb HY ⊕ C) Bool :=
  (T.via note []).bind fun r => .ask (.inl (.key r.1.1)) fun a => match a with
    | .inl (.key (some k)) => if P.Signed once r.2 r.1.2.1 then .ret false else viaHash (vf k r.1.2.1 r.1.2.2)
    | _ => .ret false
noncomputable def forge (P : Pol Pt) (once : Bool) (vf : Pb → In → Out → Prog HX HY Bool) (R : Res (SH Pt In HX) (SB Pb HY) A C)
    (T : Prog (SH Pt In HX ⊕ A) (SB Pb HY ⊕ C) (Pt × In × Out)) : Rat := ((game P once vf T).out R.sys).Pr id

/-- **EUF-CMA** of the single-party scheme: B gets the public key, calls H (inl) and the signer (inr), and wins on a message
that it did not ask for. -/
noncomputable def cma (F : Alg K Pb In Out HX HY) (vf : Pb → In → Out → Prog HX HY Bool) (uY : List HY)
    (B : Pb → Prog (HX ⊕ In) (HY ⊕ Out) (In × Out)) : Rat :=
  F.gen.E fun k => ((((B (F.pub k)).via (fun (l : List In) q => match q with
      | .inl x => (call x).map fun y => (.inl y, l)
      | .inr m => (F.eval k m).map fun o => (.inr o, m :: l)) []).bind fun r =>
        if r.1.1 ∈ r.2 then .ret false else vf (F.pub k) r.1.1 r.1.2).out ⟨Table HX HY, .pure [], lazy uY⟩).Pr id

end Frm
