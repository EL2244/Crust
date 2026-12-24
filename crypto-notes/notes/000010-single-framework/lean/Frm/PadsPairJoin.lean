import Frm.PadsPair
namespace Frm.Sum
open Skel Comp Lean.Grind Frm.Lss
variable {Pt R K Pb L X O A C A' C' : Type} [CommRing K] [Mod K X] [Mod K O] {δ : Rat}

/-- **Weighted shares under pairwise pads realize sums**, beside verified openings, on any source of shares that realizes the
dealt source. -/
theorem padsPair_of (S : Par Pt R K) (co : List Pt → Pt × R → K) (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop) {d : Dist O}
    (hS : S.Hides B.cor) (hQ : S.Quorum B.cor B.Q) (hL : Linear K B) (hQ' : SumSets S co Q') (hd : Flat K d) {Z : Src Pt Pb X A C}
    {Y : Src Pt Pb (R → X) A' C'} {τ} (h : Realizes δ Y τ ((deal S B.cor B.x0).on Z)) :
    Realizes δ (padEnginePair S co B Q' d Y)
      ((padPair K B.cor d _ _ _ _).comp ((((τ.left _ _).left _ _).right _ _).comp (padSim S co B.cor d A C))) ((gbox B Q').on Z) :=
  ((padPair_realizes_pad S co B Q' hd (fun x q => (hQ' x q).2.1) Y).trans (pads_of S co B Q' d hS hQ hL hQ' hd h)).mono
    (le_of_eq' (Rat.zero_add δ))

end Frm.Sum
