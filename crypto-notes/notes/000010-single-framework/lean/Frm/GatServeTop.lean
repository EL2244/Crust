import Frm.GatServeCov
namespace Frm.Sum
open Skel Comp Lean.Grind Frm.Lss Frm.Arr
variable {Pt R K Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O] {S : Par Pt R K} {co : List Pt → Pt × R → K}
  {B : BoxPar Pt X O} {Q' : GReq Pt L X O → Prop} {d : Dist O} {U₀ : Dist (Nat → X)}

section plain
variable (hL : Linear K B) (hQ' : SumSets S co Q') (hd : d.mass = 1) (γ : GReq Pt L X O → Nat) (Z : Src Pt Pb X A C)
include hL hQ' hd
/-- **Plain sums on the ordinary dealer give their values**, with pads over all of W. -/
theorem padAll_serves_dealer (T : Dl.Born Z.init Z.hon Z.adv) (hc : ∀ i, S.com i = 0) (hU : U₀.mass = 1) :
    Realizes 0 ((fairSum B Q' γ).on Z) (padAdder K S co B.cor (fun _ => .ret 0) A C)
      (padEngineAll S co B Q' d (Dl.dealerG S B.cor U₀ T)) :=
  summers_serve (Dl.dealerDeals B.cor B.x0 Z T hc hU) (padsAllZero B.cor hd) hL hQ'
end plain

end Frm.Sum
