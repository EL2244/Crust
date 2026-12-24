import Frm.PadsPairJoin
namespace Frm.Sum
open Skel Skel.Dist Comp Lean.Grind Frm.Lss
variable {Pt R K Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O]

/-- The simulator that names no pad. -/
def noName (N : Type) : Simu Empty Empty N Unit := ⟨Unit, (), fun _ e => e.elim⟩
omit [Mod K X] in
theorem pads_all (cor : Pt → Bool) (d : Dist O) :
    Realizes 0 (pads (L := L) (X := X) K cor d) (noName _) (padsAll K cor d) :=
  Le.of_map (R := pads K cor d) (R' := (noName _).on (padsAll K cor d)) (fun s => ((), (fun _ _ => 0, s)))
    (fun G => (E_map _ _ _).trans ((E_pure _ _).trans (E_pure _ _).symm))
    (fun s q G => by
      have z : neg K (corSum K cor (fun _ _ => 0) q.2) = 0 := by rw [corSum, msum_zero, neg, smul_zero]
      simp only [padsAll, pads, E_map]
      cases lookup (s q.2) q.1 with
      | some p => simp only [E_pure]; exact (E_map _ _ _).trans (E_pure _ _)
      | none => simp only [E_map, z, madd_zero]; exact E_map2 _ _ _ _)
    fun _ e => e.elim
/-- **Weighted shares under pairwise pads realize weighted shares under pads over all of W**, on any source of shares. -/
theorem padPair_realizes_all (S : Par Pt R K) (co : List Pt → Pt × R → K) (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop)
    {d : Dist O} (hd : Flat K d) (hn : ∀ x, Q' x → x.r.W.Nodup) (Y : Src Pt Pb (R → X) A C) :
    Realizes 0 (padEnginePair S co B Q' d Y) ((padPair K B.cor d _ _ _ _).comp (((noName _).right _ _).right _ _))
      (padEngineAll S co B Q' d Y) :=
  ((padPair_realizes_pad S co B Q' hd hn Y).trans (((pads_all B.cor d).parR _).under _)).mono (le_of_eq' (Rat.add_zero 0))

end Frm.Sum
