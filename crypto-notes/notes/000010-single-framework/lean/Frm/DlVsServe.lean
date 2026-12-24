import Frm.GatServeTop
import Frm.DlVs
import Frm.DlMacServe
namespace Frm.Mac.Vs
open Skel Lean.Grind Frm.Lss Frm.Sum Frm.Dl Frm.Arr
open Comp (Res Realizes)
section
variable {Pt Rw K Pb L X O A C A' C' : Type} [CommRing K] [Mod K X] [Mod K O] {lam : Nat} {B : BoxPar Pt X O}

/-- The layer with all keys from one distribution serves if the layer below serves sums. -/
theorem servesB (γ) (n : Nat) (hL : Linear K B) (Z : Src Pt Pb X A C) {R : Al Pt K → Be Pt X lam → Res _ _ A' C'} {ρ}
    (h : ∀ α β, Realizes 0 ((fairSum (lowB K lam B) (lowQ B) γ).on (macSrc α β Z)) ρ (R α β)) {Ω : Dist (Al Pt K)}
    {D : Dist (Be Pt X lam)} (hΩ : Ω.mass = 1) (hD : D.mass = 1) :
    Realizes 0 ((fair (L := L) B Late.whole (some n)).on Z) ((relay B.cor).comp ((ρ.left _ _).right _ _)) (engineB B n Ω D R) :=
  serves_mix hΩ fun _ => serves_mix hD fun _ => serves_keys γ n hL Z h _ _
/-- The coordinator for sums of values and MAC values under pads over all of W, of which it names none. -/
noncomputable def auAdder (L O : Type) [Mod K O] (lam : Nat) (S : Par Pt Rw K) (co : List Pt → Pt × Rw → K) (cor : Pt → Bool) (A C : Type) :=
  padAdder (L := Req Pt L X O) (X := Au Pt lam X) (O := Au Pt lam O) (A₂ := Naming Pt (Req Pt L X O) (Au Pt lam X) (Au Pt lam O))
    (C₂ := Unit) K S co cor (fun _ => .ret 0) A C
theorem dealer_sums (S : Par Pt Rw K) (co : List Pt → Pt × Rw → K) (hQ : SumSets S co (lowQ (L := L) (lam := lam) B))
    {d : Dist (Au Pt lam O)} (hd : d.mass = 1) {Y : Src Pt Pb X A C} (Z : Born Y.init Y.hon Y.adv) (hc : ∀ i, S.com i = 0)
    {U : Dist (Nat → Au Pt lam X)} (hU : U.mass = 1) (α : Al Pt K) (β : Be Pt X lam) :
    Realizes 0 ((fairSum (lowB K lam B) (lowQ B) fun _ => 0).on (macSrc α β Y)) (auAdder L O lam S co B.cor A C)
      (padEngineAll (L := Req Pt L X O) S co (lowB K lam B) (lowQ B) d (dealerG S B.cor U (macBorn α β Z))) :=
  padAll_serves_dealer (B := lowB K lam B) (fun _ _ x => x) hQ hd _ (macSrc α β Y) (macBorn α β Z) hc hU
end
end Frm.Mac.Vs

namespace Frm.Mac.Vs
open Skel Skel.Dist Classical Lean.Grind Frm.Lss Frm.Sum Frm.Dl Frm.Arr
open Comp (Realizes)
variable {Pt F Pb L X O A C : Type} {lam N : Nat} {B : BoxPar Pt X O} [Field F] [Mod F X] [Mod F O] {f : Nat} {pt inv : Pt → F}
  (hu : ∀ i j, i ≠ j → ∃ u, u * (pt i - pt j) = 1) (hQ : ∀ W, B.Q W → Big (f + 1) W)
  (U : Lists Pt F X O lam N) {Y : Src Pt Pb X A C} (Z : Born Y.init Y.hon Y.adv)
include hu hQ
theorem belowO_serves (α : Al Pt F) (β : Be Pt X lam) : Realizes 0 ((fairSum (lowB F lam B) (lowQ B) fun _ => 0).on (macSrc α β Y))
    (auAdder L O lam (sham f pt inv []) (coOf (sham f pt inv [])) B.cor A C) (belowO L f pt inv B U Z α β) := by
  have s : SumSets (sham f pt inv []) (coOf (sham f pt inv [])) (lowQ (L := L) (lam := lam) B) :=
    shamir_sums (fun i j x _ => hu i j x) fun _ ⟨r, e, q⟩ => by subst e; exact ⟨rfl, (hQ _ q).1, 0, fun _ _ => rfl, (hQ _ q).2⟩
  have m1 : (unif U.out).mass = 1 := (flat_unif (K := F) U.out U.full.2.2.2.2.1 U.full.2.2.2.2.2).mass
  have m2 : (coins F (unif U.aux) f).mass = 1 :=
    Lss.coins_mass (mass_unif fun e => by have := U.full.2.2.1.2 (lowB F lam B).x0; rw [e] at this; cases this) f
  unfold belowO ordinary
  exact dealer_sums _ _ s m1 Z (fun _ => rfl) m2 α β
/-- **Verified sums on the ordinary dealer serve** when every set B.Q allows has at least f + 1 parties. -/
theorem serves_ordinary (hL : Linear F B) (n : Nat) : Realizes 0 ((fair (L := L) B Late.whole (some n)).on Y) ((relay B.cor).comp
      (((auAdder L O lam (sham f pt inv []) (coOf (sham f pt inv [])) B.cor A C).left _ _).right _ _))
    (ordinaryVs f pt inv B n U Z) := by
  have m1 : (alLaw U.pts U.fld lam).mass = 1 :=
    (Unif.map_mass _ _).trans (prodF_mass _ (fun _ => Comp.iid_mass (mass_unif (List.ne_nil_of_mem (U.full.2.1.2 0))) lam) _)
  have m2 : (beLaw (K := F) U.bet).mass = 1 :=
    (Unif.map_mass _ _).trans (mass_unif (List.ne_nil_of_mem (U.full.2.2.2.1.2 fun _ _ _ => B.x0)))
  exact servesB (fun _ => 0) n hL Y (belowO_serves hu hQ U Z) m1 m2
end Frm.Mac.Vs

namespace Frm.Mac
open Comp Lean.Grind Frm.Lss Frm.Arr
variable {Pt F Pb L X O A C : Type} [Field F] [Mod F X] [Mod F O]
/-- **MAC openings over a field on the ordinary dealer serve**: distinct nonzero points, at most f corrupt parties, sets of
more than f parties. -/
theorem serves_field (f lam n : Nat) {pt : Pt → F} (h0 : ∀ i, pt i ≠ 0) (h1 : ∀ i j, i ≠ j → pt i ≠ pt j) (B : BoxPar Pt X O)
    {all : List Pt} (hm : ∀ i, i ∈ all) (few : (all.filter B.cor).length ≤ f) (hQ : ∀ W, B.Q W → W.Nodup ∧ f + 1 ≤ W.length)
    (hL : Linear F B) {uK : List F} (hK : uK ≠ []) {u : List X} (hu : u ≠ []) {Y : Src Pt Pb X A C} (Z : Dl.Born Y.init Y.hon Y.adv) :
    let S := shamir (fun _ => 0) (fun _ => f) pt (fun i => (pt i)⁻¹) fun _ => []
    Realizes 0 ((fair (L := L) B Late.whole (some n)).on Y) (relay S B.cor (fromHoldings S B.cor) fun a => inR (call a))
      (engine S B lam n (shamirDealer f lam pt B.cor all uK u Z)) :=
  serves_dealer (S := shamir (fun _ => 0) (fun _ => f) pt (fun i => (pt i)⁻¹) fun _ => all.filter B.cor) B Z (fun _ => rfl)
    (shamir_hides (fun i => by have := Field.mul_inv_cancel (h0 i); grind) (fun _ => few) fun j x => List.mem_filter.2 ⟨hm j, x⟩)
    (shamir_sets (fun i j e _ => ⟨(pt i - pt j)⁻¹, by
      have := Field.mul_inv_cancel (a := pt i - pt j) fun z => h1 i j e (by grind); grind⟩)
      fun W q => ⟨(hQ W q).1, 0, fun _ _ => rfl, (hQ W q).2⟩) hL (keyLaw_mass all hK lam) (dealLaw_mass all all hu f lam) lam n
end Frm.Mac
