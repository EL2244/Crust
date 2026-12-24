import Frm.DlVsServe
import Frm.DlTop
import Frm.PadsPairQuad
namespace Frm.Mac.Vs
open Skel Skel.Dist Lean.Grind Frm.Lss Frm.Sum Frm.Dl Frm.Arr
open Comp (Res Le Realizes)
variable {Pt F Pb L X O A C : Type} {lam N : Nat} {B : BoxPar Pt X O} [Field F] [Mod F X] [Mod F O] {f : Nat} {pt inv : Pt → F}
  (hu : ∀ i j, i ≠ j → ∃ u, u * (pt i - pt j) = 1) (hQ : ∀ W, B.Q W → Big (f + 1) W)
  (U : Lists Pt F X O lam N) {Y : Src Pt Pb X A C} (Z : Born Y.init Y.hon Y.adv)
/-- The coordinator for sums of values and MAC values under pairwise pads. -/
noncomputable def pairAdder (L O : Type) [Mod F O] (lam f : Nat) (pt inv : Pt → F) (cor : Pt → Bool) (A C : Type) :=
  padAdder (L := Req Pt L X O) (X := Au Pt lam X) (O := Au Pt lam O) F (sham f pt inv []) (coOf (sham f pt inv [])) cor
    (corPads F cor) A C
omit hu hQ U Z in
theorem le_mix {W H D : Type} (d : Dist W) {R R' : W → Res H D A C} (h : ∀ ω, Le 0 (R ω) (R' ω)) : Le 0 (mix d R) (mix d R') :=
  fun _ T g hg => by
    rw [out_mix, out_mix, Rat.add_zero]
    exact E_mono d fun ω => Rat.le_trans (h ω _ T g hg) (le_of_eq' (Rat.add_zero _))
include hu hQ
/-- **Verified sums on the ordinary dealer, pairwise pads and tags, with no cap, serve** among f + 1 parties, with any members
corrupt, for each number n of deliveries. -/
theorem vsums_serve (hL : Linear F B) (n : Nat) : Realizes 0 ((fair (L := L) B Late.whole (some n)).on Y)
    ((relay B.cor).comp (((pairAdder (X := X) L O lam f pt inv B.cor A C).left _ _).right _ _)) (vsums f pt inv B U Z L) := by
  have s : SumSets (sham f pt inv []) (coOf (sham f pt inv [])) (lowQ (L := L) (lam := lam) B) :=
    shamir_sums (fun i j x _ => hu i j x) fun _ ⟨r, e, q⟩ => by subst e; exact ⟨rfl, (hQ _ q).1, 0, fun _ _ => rfl, (hQ _ q).2⟩
  have a := servesB (L := L) (fun _ => 0) n hL Y (R := belowP f pt inv B U Z L) (fun α β =>
    padPair_serves_dealer (B := lowB F lam B) (Z := macSrc α β Y) (flat_unif (K := F) U.out U.full.2.2.2.2.1 U.full.2.2.2.2.2).mass
      (fun _ _ x => x) (macBorn α β Z) (fun _ => rfl) s _ (unif_coins_mass U.full.2.2.1.2 _))
    (alLaw_mass U.pts (List.ne_nil_of_mem (U.full.2.1.2 0)) lam)
    ((Unif.map_mass _ _).trans (mass_unif (List.ne_nil_of_mem (U.full.2.2.2.1.2 fun _ _ _ => B.x0))) : (beLaw (K := F) U.bet).mass = 1)
  have b : Le 0 (engineB B n (alLaw U.pts U.fld lam) (beLaw (K := F) U.bet) (belowP f pt inv B U Z L)) (vsums f pt inv B U Z L) :=
    le_mix _ fun _ => le_mix _ fun _ => (cap_both B n _ _ _).2
  exact (Comp.Le.trans a (Comp.Le.simu _ b)).mono (le_of_eq' (Rat.add_zero 0))
end Frm.Mac.Vs
