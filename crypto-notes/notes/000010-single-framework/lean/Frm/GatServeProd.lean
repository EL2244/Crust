import Frm.GatServeTop
import Frm.DlLayers
import Frm.DlLive
namespace Frm.Dl
open Skel Comp Lean.Grind Frm.Sum Frm.Arr
variable {Pt K Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O] {f : Nat} {pt inv : Pt → K} {cor : Pt → Bool}

/-- **Sums of a linear map plus a product among 2f + 1 parties give their values**, on the system of quad_ordinary. -/
theorem quad_serves (dif : ∀ i j, i ≠ j → ∃ u, u * (pt i - pt j) = 1) {u : List X} (hm : ∀ x, x ∈ u) {Y : Src Pt Pb X A C}
    (Z : Born Y.init Y.hon Y.adv) (Q' : GReq Pt L X O → Prop) (x0 : X)
    (hQ' : ∀ x, Q' x → x.gate = false ∧ Quad K x.r.G x.r.fn ∧ Big (2 * f + 1) x.r.W) {d : Dist O} (hd : d.mass = 1) :
    Realizes 0 ((fairSum ⟨cor, fun _ => False, fun _ _ => True, x0⟩ Q' fun _ => 0).on Y)
      (quadAdder K cor (locP (sham f pt inv []) (coM (sham f pt inv []))) (fun _ => .ret 0) A C)
      (quadEngineAll K (locP (sham f pt inv []) (coM (sham f pt inv []))) cor Q' d (ordinary f pt inv cor u Z)) :=
  quads_serve (B := ⟨cor, fun _ => False, fun _ _ => True, x0⟩) (dealerDeals cor x0 Y Z (fun _ => rfl) (unif_coins_mass hm _))
    (padsAllZero cor hd) (fun _ h => h) (fun _ => ⟨fun h => ⟨h, trivial, fun _ _ => trivial⟩, And.left⟩)
    (adds_prod (shamir_mult (fun i j e _ => dif i j e) fun x q => ⟨(hQ' x q).2.2.1, 0, fun _ _ => rfl, (hQ' x q).2.2.2⟩)
      fun x q => ⟨(hQ' x q).1, (hQ' x q).2.1⟩)

end Frm.Dl
