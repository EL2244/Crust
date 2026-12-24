import Frm.PubBad
import Frm.KeyJoin
import Frm.LssServeInst
namespace Frm.Pub
open Skel Skel.Prog Comp Classical Frm.Arr
variable {Pt Pb L X O σ : Type}

section
variable (B : BoxPar Pt X O) (quo : List Pt → List Pt → Prop) (cap : Option Nat) (st : Step σ (Pt × Nat) (Option (Pb × X)))
  (t : BSt Pt Pb L X O) (m : Nat) (s : σ)
noncomputable def fairH : Step ((BSt Pt Pb L X O × Nat) × σ) (BH Pt L X O) (BB Pb O) := wrap (fair B quo cap).hon st
noncomputable def fairN : Step ((BSt Pt Pb L X O × Nat) × σ) (Req Pt L X O × List Pt) O := wrap (fair (Pb := Pb) B quo cap).net st
theorem fair_hon (q) (G) : (fairH B quo cap st ((t, m), s) q).E G =
    (Key.boxH B st (t, s) q).E fun r => G (r.1, ((r.2.1, m), r.2.2)) :=
  (E_wrap _ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans (E_wrap (box B).hon st t s q fun r => G (r.1, ((r.2.1, m), r.2.2))).symm)
theorem fair_net (r V) (G) : (fairN B quo cap st ((t, m), s) (r, V)).E G =
    if V ⊆ r.W ∧ quo r.W V ∧ honest B.cor V ≠ [] ∧ (∀ j ∈ honest B.cor V, t.Asked j r) ∧ Within cap (m + (honest B.cor V).length) then
      G (r.fn (t.c.val B.x0), (({ t with allowed := (honest B.cor V).map (·, r) ++ t.allowed }, m + (honest B.cor V).length), s))
    else 0 := by
  refine (E_wrap _ _ _ _ _ _).trans ?_
  simp only [fair]; split
  · exact E_ret _ _ _ _
  · exact E_run_fail _ _ _
end

end Frm.Pub
