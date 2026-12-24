import Frm.LssMut
import Frm.MacInst
namespace Frm.Mac
open Comp Lean.Grind Frm.Lss
variable {Pt R K L X O : Type} [CommRing K] [Mod K X] [Mod K O]

/-- The parties of the MPC layer on tags that are valid for each sender in tc and for what an honest sender has sent. -/
noncomputable def engineT {Pb A C : Type} (S : Par Pt R K) (B : BoxPar Pt X O) (tc : Pt → Bool) (lam n : Nat)
    (Y : Res ((Pt × Nat) ⊕ Pt) (Option (Pb × Hold Pt R X) ⊕ (Pt → Nat → K)) A C) :
    Res (BH Pt L X O) (BB Pb O) (EA Pt R L X O A) (EC Pt R L X O C) :=
  (parties S B lam n).on (Y.par (tags tc (Msg Pt R L X O)))
/-- **MAC openings without tags**: each tag is valid. -/
noncomputable def untagged {Pb A C : Type} (S : Par Pt R K) (B : BoxPar Pt X O) (lam n : Nat)
    (Y : Res ((Pt × Nat) ⊕ Pt) (Option (Pb × Hold Pt R X) ⊕ (Pt → Nat → K)) A C) := engineT (L := L) S B (fun _ => true) lam n Y

/-- The list e with the MAC values for the guess a of the key. -/
def guess (i : Pt) (r : Req Pt L X O) (e : Pt → R → O) (a : Nat → K) : Dlv Pt R L X O := (i, r, e, fun j k t => Mod.smul (a t) (e j k))

end Frm.Mac
