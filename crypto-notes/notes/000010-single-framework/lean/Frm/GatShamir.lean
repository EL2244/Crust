import Frm.GatInst
namespace Frm.Sum
open Skel Comp Lean.Grind Frm.Lss
variable {Pt R K Pb L X M U O A C A' C' : Type} [CommRing K] [Mod K X] [Mod K M] [Mod K O] {D : Dist U} {d : Dist O}
  (V : Cover K U M D d) (γ : GReq Pt L X O → Nat)

/-- The parties with masks, over pieces under pads, on a source Y of shares of values and masks. -/
noncomputable def gateEngine (S : Par Pt R K) (co : List Pt → Pt × R → K) (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop)
    (Y : Src Pt Pb (R → X × M) A' C') := (gater V γ B Q').on (quadEngine K (locP S co) B.cor (Below V γ B Q') d Y)
theorem gate_of {δ : Rat} (S : Par Pt R K) (co : List Pt → Pt × R → K) (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop)
    (hD : D.mass = 1) (hd : Flat K d) (hQ : ∀ W, ¬ B.Q W) (hL : Linear K B) (hS : S.Hides B.cor) (hV : Bilinear (X := X) V)
    (hC : Covered V γ Q') (hM : MultSets S co Q') {Z : Src Pt Pb X A C} {Y : Src Pt Pb (R → X × M) A' C'} {τ}
    (h : Realizes δ Y τ ((deal S B.cor (B.x0, V.m0)).on (covered V Z))) :
    Realizes δ (gateEngine V γ S co B Q' Y) ((((τ.left _ _).right _ _).right _ _).comp
      (((quadSim S (locP S co) B.cor d A C).right _ _).comp (covSim V γ B.cor A C))) ((gbox B Q').on Z) :=
  Le.mono ((((h.parL _).under _).under _).trans (gate_realizes V γ S co B Q' hD hd hQ hL hS hV hC hM Z))
    (le_of_eq' (Rat.add_zero δ))
/-- Sets of 2 deg + 1 members of a committee; a conditional request reads the record γ x of its mask, its errors fit, and its set is
the one that belongs to this record. -/
def GateSets (com : Pt → Nat) (deg : Nat → Nat) (Wof : Nat → List Pt) (x : GReq Pt L X O) : Prop :=
  x.r.W.Nodup ∧ (∃ c, (∀ j ∈ x.r.W, com j = c) ∧ 2 * deg c + 1 ≤ x.r.W.length) ∧
    (x.gate = true → γ x ∈ x.r.G ∧ (∀ v, V.fit (γ x) (errs K x v)) ∧ x.r.W = Wof (γ x))
/-- **Conditional sums on Shamir shares**: at most deg c corrupt members in committee c, sets of 2 deg + 1, one message for each request. -/
theorem shamir_gate {com : Pt → Nat} {deg : Nat → Nat} {pt inv : Pt → K} {bad : Nat → List Pt} (Wof : Nat → List Pt)
    (B : BoxPar Pt X O) (hi : ∀ i, inv i * pt i = 1) (hu : ∀ i j, i ≠ j → com i = com j → ∃ u, u * (pt i - pt j) = 1)
    (few : ∀ c, (bad c).length ≤ deg c) (hc : ∀ j, B.cor j = true → j ∈ bad (com j)) (hD : D.mass = 1) (hd : Flat K d)
    (hQ : ∀ W, ¬ B.Q W) (hL : Linear K B) (hV : Bilinear (X := X) V) (Z : Src Pt Pb X A C) :
    Realizes 0 (gateEngine V γ (shamir com deg pt inv bad) (coM (shamir com deg pt inv bad)) B (GateSets V γ com deg Wof)
        ((deal (shamir com deg pt inv bad) B.cor (B.x0, V.m0)).on (covered V Z)))
      (((quadSim (shamir com deg pt inv bad) (locP (shamir com deg pt inv bad) (coM (shamir com deg pt inv bad))) B.cor d A C).right
        _ _).comp (covSim V γ B.cor A C)) ((gbox B (GateSets V γ com deg Wof)).on Z) :=
  gate_realizes V γ _ _ B _ hD hd hQ hL (shamir_hides hi few hc) hV
    (fun _ q g => ⟨(q.2.2 g).1, (q.2.2 g).2.1, fun _ q' g' e => by rw [(q'.2.2 g').2.2, e, (q.2.2 g).2.2]⟩)
    (shamir_mult hu fun _ q => ⟨q.1, q.2.1⟩) Z

end Frm.Sum
