import Frm.PadsAll
import Frm.SumProd
namespace Frm.Sum
open Skel Comp Lean.Grind Frm.Lss
variable {Pt R K Pb L X M U O A C A' C' : Type} [CommRing K] [Mod K X] [Mod K M] [Mod K O] {δ : Rat}

/-- **Sums under pads over all of W**, on any source of shares that realizes the dealt source. -/
theorem padsAll_of (S : Par Pt R K) (co : List Pt → Pt × R → K) (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop) (d : Dist O)
    (hS : S.Hides B.cor) (hQ : S.Quorum B.cor B.Q) (hL : Linear K B) (hQ' : SumSets S co Q') (hd : Flat K d)
    {Z : Src Pt Pb X A C} {Y : Src Pt Pb (R → X) A' C'} {τ} (h : Realizes δ Y τ ((deal S B.cor B.x0).on Z)) :
    Realizes δ (padEngineAll S co B Q' d Y)
      ((padShift K B.cor _ _ _ _).comp ((((τ.left _ _).left _ _).right _ _).comp (padSim S co B.cor d A C))) ((gbox B Q').on Z) :=
  ((padAll_realizes_pad S co B Q' d Y).trans (pads_of S co B Q' d hS hQ hL hQ' hd h)).mono (le_of_eq' (Rat.zero_add δ))
/-- **Local pieces under pads over all of W**, on any source of shares that realizes the dealt source. -/
theorem quadAll_of (S : Par Pt R K) (loc : Loc Pt R L X O) (cor : Pt → Bool) (Q' : GReq Pt L X O → Prop) (d : Dist O) (x0 : X)
    (hS : S.Hides cor) (hA : Adds S loc Q') (hd : Flat K d) {Z : Src Pt Pb X A C} {Y : Src Pt Pb (R → X) A' C'} {τ}
    (h : Realizes δ Y τ ((deal S cor x0).on Z)) :
    Realizes δ (quadEngineAll K loc cor Q' d Y) (((τ.left _ _).right _ _).comp ((quadShift K cor _ _).comp (quadSim S loc cor d A C)))
      ((qbox cor x0 Q').on Z) :=
  (((h.parL _).under _).trans (quadAll_realizes S loc cor Q' d x0 hS hA hd Z)).mono (le_of_eq' (Rat.add_zero δ))
/-- **Conditional sums under pads over all of W**, on any source of shares that realizes the dealt values and masks. -/
theorem gateAll_of {D : Dist U} {d : Dist O} (V : Cover K U M D d) (γ : GReq Pt L X O → Nat) (S : Par Pt R K)
    (co : List Pt → Pt × R → K) (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop) (hD : D.mass = 1) (hd : Flat K d)
    (hQ : ∀ W, ¬ B.Q W) (hL : Linear K B) (hS : S.Hides B.cor) (hV : Bilinear (X := X) V) (hC : Covered V γ Q') (hM : MultSets S co Q')
    {Z : Src Pt Pb X A C} {Y : Src Pt Pb (R → X × M) A' C'} {τ} (h : Realizes δ Y τ ((deal S B.cor (B.x0, V.m0)).on (covered V Z))) :
    Realizes δ (gateEngineAll V γ S co B Q' Y) ((((τ.left _ _).right _ _).right _ _).comp (gateSimAll V γ S co B.cor A C))
      ((gbox B Q').on Z) :=
  ((((h.parL _).under _).under _).trans (gateAll_realizes V γ S co B Q' hD hd hQ hL hS hV hC hM Z)).mono (le_of_eq' (Rat.add_zero δ))
/-- **One sum of a linear map plus a product**, combined with programs, under pads over all of W and on any source of shares that
realizes the dealt source. -/
theorem prod_onceAll {In Sl HX HY : Type} {S : Par Pt R K} {co} {Q' : GReq Pt (Lab Sl In) X O → Prop} (hM : MultSets S co Q')
    (hq : ∀ x, Q' x → x.gate = false ∧ Quad K x.r.G x.r.fn)
    (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (ho : Γ.once = true) (hL : Local Γ) (hS : S.Hides P.cor) {d : Dist O} (hd : Flat K d)
    (x0 : X) (uY : List HY) {Z : Src Pt Pb X A C} {Y : Src Pt Pb (R → X) A' C'} {τ} (h : Realizes δ Y τ ((deal S P.cor x0).on Z)) :
    Realizes δ (schemeS Γ first P uY (quadEngineAll K (locP S co) P.cor (fun x => Q' x ∧ x.Ok ⟨P.cor, fun _ => False, Rd, x0⟩) d Y))
      (simAll Γ first P ⟨P.cor, fun _ => False, Rd, x0⟩ Q' (.pure Γ.o0)
        (((τ.left _ _).right _ _).comp ((quadShift K P.cor _ _).comp (quadSim S (locP S co) P.cor d A C)))) (ideal Γ P x0 uY Z) :=
  sum_once Γ P ho hL ⟨P.cor, fun _ => False, Rd, x0⟩ rfl (fun _ _ h => h) Q' uY (by
    rw [gbox_qbox _ (fun _ h => h)]
    exact quadAll_of S _ P.cor _ d x0 hS (adds_prod (fun x q => hM x q.1) fun x q => hq x q.1) hd h)
end Frm.Sum
