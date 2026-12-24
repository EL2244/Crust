import Frm.DlGate
import Frm.PadsMore
import Frm.LssBare
import Frm.QuoLss
namespace Frm.Dl
open Skel Skel.Dist Comp Lean.Grind Frm.Lss Frm.Sum
variable {Pt K Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O]

/-- Shamir sharing of degree f in one committee. The list bad enters only the sharing of 1 that simulators use. -/
def sham (f : Nat) (pt inv : Pt → K) (bad : List Pt) : Par Pt Pt K := shamir (fun _ => 0) (fun _ => f) pt inv fun _ => bad
/-- The points and their differences are invertible, and bad lists at most f parties, among them all corrupt ones. -/
structure Few (f : Nat) (pt inv : Pt → K) (bad : List Pt) (cor : Pt → Bool) : Prop where
  inv : ∀ i, inv i * pt i = 1
  dif : ∀ i j, i ≠ j → ∃ u, u * (pt i - pt j) = 1
  len : bad.length ≤ f
  mem : ∀ j, cor j = true → j ∈ bad
/-- Sets without repeats of at least t parties. -/
def Big (t : Nat) (W : List Pt) : Prop := W.Nodup ∧ t ≤ W.length
/-- **The ordinary dealer**: polynomials of degree f with coefficients uniform on u. Only the view of a corrupt party reads cor. -/
noncomputable def ordinary (f : Nat) (pt inv : Pt → K) (cor : Pt → Bool) (u : List X) {Y : Src Pt Pb X A C}
    (Z : Born Y.init Y.hon Y.adv) := dealerG (sham f pt inv []) cor (coins K (unif u) f) Z
noncomputable def simO (K : Type) [CommRing K] [Mod K X] (f : Nat) (cor : Pt → Bool) (u : List X) (born : A → C → Option Nat) :=
  simG Pt cor (coins K (unif u) f) born

variable {f : Nat} {pt inv : Pt → K} {bad : List Pt} {cor : Pt → Bool}
theorem Few.hides (h : Few f pt inv bad cor) : (sham f pt inv bad).Hides cor := shamir_hides h.inv (fun _ => h.len) h.mem
theorem Few.quorum (h : Few f pt inv bad cor) {Q : List Pt → Prop} (hQ : ∀ W, Q W → Big (2 * f + 1) W) :
    (sham f pt inv bad).Quorum cor Q :=
  shamir_quorum (fun i j e _ => h.dif i j e) fun W q => ⟨(hQ W q).1, 0, fun _ _ => rfl, by
    have a := Comp.Late.len_split W cor
    have b := Comp.Late.len_le (m := bad) ((hQ W q).1.filter cor) fun j hj => h.mem j (List.mem_filter.1 hj).2
    have := (hQ W q).2; have := h.len; omega⟩
variable {u : List X} (hn : u.Nodup) (hm : ∀ x, x ∈ u) {Y : Src Pt Pb X A C} (Z : Born Y.init Y.hon Y.adv)
include hn hm
/-- **The ordinary dealer realizes the dealing** whose sharing of 1 vanishes on bad. -/
theorem ordinary_realizes (h : Few f pt inv bad cor) (x0 : X) :
    Realizes 0 (ordinary f pt inv cor u Z) (simO K f cor u Z.born) ((deal (sham f pt inv bad) cor x0).on Y) :=
  dealerG_realizes (S := sham f pt inv bad) Y Z (fun _ => rfl) h.hides (fair_unif (sham f pt inv bad) hn hm)
/-- **Shamir openings among 2f + 1 parties on the ordinary dealer realize F_open.** -/
theorem open_ordinary (B : BoxPar Pt X O) (h : Few f pt inv bad B.cor) (hQ : ∀ W, B.Q W → Big (2 * f + 1) W) (hL : Linear K B) :
    Realizes 0 (engine (L := L) (sham f pt inv []) B (ordinary f pt inv B.cor u Z))
      ((((simO K f B.cor u Z.born).left _ _).right _ _).comp (sim (sham f pt inv bad) B.cor A C)) ((box B).on Y) :=
  lss_of (sham f pt inv bad) B h.hides (h.quorum hQ) hL (ordinary_realizes hn hm Z h B.x0)
/-- **The same with unchecked opening shares** for the requests outside V, among sets of any size. -/
theorem mixed_ordinary (B : BoxPar Pt X O) (V : Req Pt L X O → Prop) (h : Few f pt inv bad B.cor)
    (hQ : ∀ r, V r → Big (2 * f + 1) r.W) (hL : Linear K B) :
    Realizes 0 (engineV (sham f pt inv []) B V (ordinary f pt inv B.cor u Z))
      ((((simO K f B.cor u Z.born).left _ _).right _ _).comp (simV (sham f pt inv bad) B.cor V A C)) ((box B).on Y) :=
  mixed_of (sham f pt inv bad) B V h.hides (fun r v => h.quorum fun _ e => e ▸ hQ r v) hL (ordinary_realizes hn hm Z h B.x0)
/-- **Openings from quorums of 2f + 1 parties on the ordinary dealer realize F_open with delivery by quorums.** -/
theorem quorum_ordinary (B : BoxPar Pt X O) (quo : List Pt → List Pt → Prop) (h : Few f pt inv bad B.cor)
    (hQ : ∀ W V, B.Q W → quo W V → Big (2 * f + 1) V) (hL : Linear K B) :
    Realizes 0 (Quo.engine (L := L) (sham f pt inv []) B quo (ordinary f pt inv B.cor u Z))
      ((((simO K f B.cor u Z.born).left _ _).right _ _).comp (Quo.sim (sham f pt inv bad) B.cor quo A C)) ((Late.qbox B quo).on Y) :=
  Quo.quorum_lss_of (sham f pt inv bad) B quo h.hides (h.quorum fun V ⟨W, a, b⟩ => hQ W V a b) hL (ordinary_realizes hn hm Z h B.x0)
/-- **Plain sums among f + 1 parties, beside openings among 2f + 1, on the ordinary dealer and pads over all of W.** -/
theorem sums_ordinary (B : BoxPar Pt X O) (Q' : GReq Pt L X O → Prop) (h : Few f pt inv bad B.cor)
    (hQ : ∀ W, B.Q W → Big (2 * f + 1) W) (hL : Linear K B) (hQ' : ∀ x, Q' x → x.gate = false ∧ Big (f + 1) x.r.W)
    {d : Dist O} (hd : Flat K d) :
    Realizes 0 (padEngineAll (sham f pt inv []) (coOf (sham f pt inv [])) B Q' d (ordinary f pt inv B.cor u Z))
      ((padShift K B.cor _ _ _ _).comp (((((simO K f B.cor u Z.born).left _ _).left _ _).right _ _).comp
        (padSim (sham f pt inv bad) (coOf (sham f pt inv [])) B.cor d A C))) ((gbox B Q').on Y) :=
  padsAll_of (sham f pt inv bad) (coOf (sham f pt inv bad)) B Q' d h.hides (h.quorum hQ) hL
    (shamir_sums (fun i j e _ => h.dif i j e) fun x q => ⟨(hQ' x q).1, (hQ' x q).2.1, 0, fun _ _ => rfl, (hQ' x q).2.2⟩) hd
    (ordinary_realizes hn hm Z h B.x0)
/-- **Sums of a linear map plus a product among 2f + 1 parties**, on the ordinary dealer and pads over all of W. -/
theorem quad_ordinary (Q' : GReq Pt L X O → Prop) (h : Few f pt inv bad cor) (x0 : X)
    (hQ' : ∀ x, Q' x → x.gate = false ∧ Quad K x.r.G x.r.fn ∧ Big (2 * f + 1) x.r.W) {d : Dist O} (hd : Flat K d) :
    Realizes 0 (quadEngineAll K (locP (sham f pt inv []) (coM (sham f pt inv []))) cor Q' d (ordinary f pt inv cor u Z))
      ((((simO K f cor u Z.born).left _ _).right _ _).comp ((quadShift K cor _ _).comp
        (quadSim (sham f pt inv bad) (locP (sham f pt inv []) (coM (sham f pt inv []))) cor d A C))) ((qbox cor x0 Q').on Y) :=
  quadAll_of (sham f pt inv bad) (locP (sham f pt inv bad) (coM (sham f pt inv bad))) cor Q' d x0 h.hides
    (adds_prod (shamir_mult (fun i j e _ => h.dif i j e) fun x q => ⟨(hQ' x q).2.2.1, 0, fun _ _ => rfl, (hQ' x q).2.2.2⟩)
      fun x q => ⟨(hQ' x q).1, (hQ' x q).2.1⟩) hd (ordinary_realizes hn hm Z h x0)

end Frm.Dl
