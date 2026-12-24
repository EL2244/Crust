import Frm.DlLive
import Frm.MacFree
import Frm.PadsPairAll
namespace Frm.Mac
open Comp Lean.Grind Frm.Lss
variable {Pt R K Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O] {okA : A → Prop} {c : A → Nat} {n : Nat}
/-- **MAC openings with no cap stop only where the source of shares stops.** -/
theorem uncapped_live (S : Par Pt R K) (B : BoxPar Pt X O) (lam : Nat)
    {Y : Res ((Pt × Nat) ⊕ Pt) (Option (Pb × Hold Pt R X) ⊕ (Pt → Nat → K)) A C} (l : Live Y (Sum.elim any any) (sides anyA anyA) okA c n) :
    Live (uncapped (L := L) S B lam Y) any anyA (Sum.elim any (Sum.elim okA any)) (Sum.elim free (Sum.elim c free)) n :=
  (l.par (tags_live B.cor n)).on (partiesU S B lam) (fun t q _ => by
    refine Tot.map (R := fun _ => True) ?_ fun _ _ => trivial
    cases q with
    | info i g => exact (tot_read1 _ i g).left.left.map fun _ _ => trivial
    | opn i r =>
      simp only [onCall]; split
      · refine (tot_readAll i _ _).left.left.bind fun x _ => ?_
        split
        · exact ((tot_call _).bind fun _ _ => tot_call _).inR.map fun _ _ => trivial
        · trivial
      · trivial
    | get i r => trivial) fun t q _ => by
    simp only [partiesU]; split
    · trivial
    · refine Tot.map (R := fun _ => True) ?_ fun _ _ => trivial
      refine (tot_call _).inR.left.bind fun α _ => ?_
      split
      · exact (tot_check _ _).inR.map fun _ _ => trivial
      · trivial
theorem Vs.partiesU_live {lam : Nat} (B : BoxPar Pt X O) (α : Vs.Al Pt K) (β : Vs.Be Pt X lam)
    {E : Res (Sum.GH Pt (Req Pt L X O) (Vs.Au Pt lam X) (Vs.Au Pt lam O)) (BB Pb (Vs.Au Pt lam O)) A C} (l : Live E any anyA okA c n) :
    Live ((Vs.partiesU B α β).on (E.par (tags B.cor (Req Pt L X O)))) any anyA (Sum.elim any (Sum.elim okA any))
      (Sum.elim free (Sum.elim c free)) n :=
  (l.par (tags_live B.cor n)).on (Vs.partiesU B α β) (fun t q _ => by
    refine Tot.map (R := fun _ => True) ?_ fun _ _ => trivial
    cases q with
    | info i g => exact (tot_call _).left.map fun _ _ => trivial
    | opn i r =>
      simp only [Vs.parties]; split
      · refine (tot_call _).left.bind fun a _ => ?_
        split
        · exact (tot_call _).inR.map fun _ _ => trivial
        · trivial
      · trivial
    | get i r => trivial) fun t q _ => by
    refine Tot.map (R := fun _ => True) ?_ fun _ _ => trivial
    rcases q with q | j
    · simp only [Vs.parties, Nat.one_ne_zero, if_false]; split
      · exact (tot_check _ _).inR.map fun _ _ => trivial
      · trivial
    · trivial
end Frm.Mac

namespace Frm.Dl
open Skel Lean.Grind Frm.Lss
variable {Pt R K Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O]
variable (S : Par Pt R K) (co : List Pt → Pt × R → K) (B : BoxPar Pt X O) (Q' : Sum.GReq Pt L X O → Prop) {d : Dist O} (hd : d.mass = 1)
include hd
/-- **Sums under pairwise pads do not stop**, on a source of shares that does not stop. -/
theorem sums_pair_total {Y : Src Pt Pb (R → X) A C} (l : Answers Y) : Answers (Sum.padEnginePair S co B Q' d Y) :=
  (Sum.summers_live l (Sum.pairPads_live B.cor hd 0) S co B Q').weaken fun q _ => by
    rcases q with q | (q | q) | q <;> exact ⟨trivial, Nat.le_refl _⟩
end Frm.Dl
