import Frm.DlLiveMore
import Frm.DlVsEx
import Frm.EvJoin
namespace Frm.Mac
open Skel.Dist Comp Lean.Grind Frm.Lss Frm.Dl
variable {Pt F Pb L X O A C : Type} [Field F] [Mod F X] [Mod F O] (f lam : Nat) (pt : Pt → F) (B : BoxPar Pt X O) (all : List Pt)
  (uK : List F) (u : List X) {Y : Src Pt Pb X A C} (Z : Born Y.init Y.hon Y.adv)

/-- **MAC openings with no ideal dealing**: Shamir shares, keys and values β from the ordinary dealer, tags, and no cap on deliveries. -/
noncomputable def openings (L : Type) :=
  uncapped (L := L) (shamir (fun _ => 0) (fun _ => f) pt (fun i => (pt i)⁻¹) fun _ => []) B lam (shamirDealer f lam pt B.cor all uK u Z)
noncomputable def simOpenings (L : Type) (n : Nat) :=
  let S := shamir (fun _ => 0) (fun _ => f) pt (fun i => (pt i)⁻¹) fun _ => all.filter B.cor
  (((dealSim S B.cor (keyLaw all uK lam) (dealLaw (coins F (unif u) f) (betaLaw F all all u lam)) Z.born).left _ _).right _ _).comp
    (sim (L := L) (O := O) S B.cor lam n (fun _ => none, none) A C)
/-- Distinct nonzero points, at most f corrupt parties, sets of more than f parties, linear maps, and lists that hold each party,
field element and value once. -/
structure Setting : Prop where
  nz : ∀ i, pt i ≠ 0
  inj : ∀ i j, i ≠ j → pt i ≠ pt j
  pts : all.Nodup ∧ ∀ i, i ∈ all
  few : (all.filter B.cor).length ≤ f
  sets : ∀ W, B.Q W → W.Nodup ∧ f + 1 ≤ W.length
  lin : Linear F B
  fld : uK.Nodup ∧ ∀ a, a ∈ uK
  val : u.Nodup ∧ ∀ x, x ∈ u
variable {f pt B all uK u} (h : Setting f pt B all uK u)
include h
theorem capped_realizes (n : Nat) : Realizes (n * ((uK.length : Rat)⁻¹) ^ lam)
    (engine (L := L) (shamir (fun _ => 0) (fun _ => f) pt (fun i => (pt i)⁻¹) fun _ => []) B lam n (shamirDealer f lam pt B.cor all uK u Z))
    (simOpenings f lam pt B all uK u Z L n) ((box B).on Y) :=
  mac_dealer_field f lam n h.nz h.inj B h.pts.1 h.pts.2 h.few h.sets h.lin h.fld.1 h.fld.2 h.val.1 h.val.2 Z
/-- **They realize F_open with error n |K|^(-lam)** against each distinguisher that makes at most n deliveries. -/
theorem openings_le (n : Nat) : LeB deliveries n (0 + n * ((uK.length : Rat)⁻¹) ^ lam) (openings f lam pt B all uK u Z L)
    ((simOpenings f lam pt B all uK u Z L n).on ((box B).on Y)) :=
  (uncapped_le _ B lam n _).trans (capped_realizes lam Z h n)
/-- **They do not stop**, on a source that does not stop. -/
theorem openings_total (l : Answers Y) : Answers (openings f lam pt B all uK u Z L) := by
  obtain ⟨I, k⟩ := shamirDealer_live f lam pt B.cor all (List.ne_nil_of_mem (h.fld.2 0)) (List.ne_nil_of_mem (h.val.2 (0 : X))) Z l
  exact (uncapped_live _ B lam ⟨I, k.mono, k.mass, k.init, fun m s q i _ => k.hon m s q i trivial, k.adv⟩).weaken fun q _ => by
    rcases q with q | (q | q) | q <;> exact ⟨trivial, Nat.le_refl _⟩
end Frm.Mac

namespace Frm.Mac.Vs
open Skel.Dist Lean.Grind Frm.Lss Frm.Sum Frm.Dl
open Comp (LeB Realizes)
variable {Pt F Pb L X O A C : Type} [Field F] [Mod F X] [Mod F O] {lam N : Nat} (f : Nat) (pt inv : Pt → F) (B : BoxPar Pt X O)
  (U : Lists Pt F X O lam N) {Y : Src Pt Pb X A C} (Z : Born Y.init Y.hon Y.adv)

/-- The layer below: uniform Shamir sharings of values and MAC values, and pieces under pairwise pads. -/
noncomputable def belowP (L : Type) (α : Al Pt F) (β : Be Pt X lam) :=
  padEnginePair (L := Req Pt L X O) (sham f pt inv []) (coOf (sham f pt inv [])) (lowB F lam B) (lowQ B) (unif U.out)
    (ordinary f pt inv B.cor U.aux (macBorn α β Z))
/-- **Verified sums with no ideal dealing**: keys, values β and shares from the ordinary dealer, pairwise pads, tags, and no cap on deliveries. -/
noncomputable def vsums (L : Type) := mix (alLaw U.pts U.fld lam) fun α => mix (beLaw (K := F) U.bet) fun β =>
  (partiesU B α β).on ((belowP f pt inv B U Z L α β).par (tags B.cor (Req Pt L X O)))
noncomputable def simVsums (L : Type) (bad : List Pt) (n : Nat) := drawn (alLaw U.pts U.fld lam) fun a0 =>
  ((((padPair F B.cor (unif U.out) _ _ _ _).comp (((((simO F f B.cor U.aux Z.born).left _ _).left _ _).right _ _).comp
    (padSim (sham f pt inv bad) (coOf (sham f pt inv [])) B.cor (unif U.out) A C))).left _ _).right _ _).comp
    (sim (L := L) B.cor n a0 (beLaw (K := F) U.bet) A C)
theorem vsums_capped (n : Nat) : LeB deliveries n 0 (vsums f pt inv B U Z L)
    (engineB B n (alLaw U.pts U.fld lam) (beLaw (K := F) U.bet) (belowP f pt inv B U Z L)) :=
  leB_mix _ fun _ => leB_mix _ fun _ => uncapped_le B n _ _ _
/-- **They do not stop**, on a source that does not stop. -/
theorem vsums_total (l : Answers Y) : Answers (vsums f pt inv B U Z L) :=
  mix_live (alLaw_mass _ (List.ne_nil_of_mem (U.full.2.1.2 0)) lam) fun α =>
    mix_live ((Unif.map_mass _ _).trans (mass_unif (List.ne_nil_of_mem (U.full.2.2.2.1.2 fun _ _ _ => 0)))) fun β =>
      (partiesU_live B α β (sums_pair_total _ _ _ _ (flat_unif (K := F) U.out U.full.2.2.2.2.1 U.full.2.2.2.2.2).mass
        (dealerG_total _ _ (unif_coins_mass U.full.2.2.1.2 _) (macBorn α β Z) (macSrc_live α β l)))).weaken fun q _ => by
        rcases q with q | q | q <;> exact ⟨trivial, Nat.le_refl _⟩
variable {f pt inv B} {bad : List Pt} (h : Few f pt inv bad B.cor) (hQ : ∀ W, B.Q W → Big (f + 1) W) (hL : Linear F B)
  (hN : ∀ G φ, B.adm G φ → ∀ g ∈ G, g < N) (n : Nat)
include h hQ hL hN
theorem capped_realizes : Realizes (0 + n * ((U.fld.length : Rat)⁻¹) ^ lam)
    (engineB B n (alLaw U.pts U.fld lam) (beLaw (K := F) U.bet) (belowP f pt inv B U Z L)) (simVsums f pt inv B U Z L bad n)
    ((Ad.vbox B).on Y) :=
  vsumB_of B hL hN (sound_unif free_field U.full.1.1 U.full.1.2 U.full.2.1.1) (Rat.pow_nonneg (Comp.natInv_nonneg _))
    (alLaw_splits B.cor _ (List.ne_nil_of_mem (U.full.2.1.2 0))) (flat_be U.full.2.2.2.1.1 U.full.2.2.2.1.2) n Y Rat.le_refl
    fun α β => padsPair_of (sham f pt inv bad) (coOf (sham f pt inv bad)) (lowB F lam B) (lowQ B) h.hides (fun _ x => x.elim)
      (fun _ _ x => x) (shamir_sums (fun i j e _ => h.dif i j e) fun _ ⟨r, e, q⟩ => by
        subst e; exact ⟨rfl, (hQ _ q).1, 0, fun _ _ => rfl, (hQ _ q).2⟩)
      (flat_unif U.out U.full.2.2.2.2.1 U.full.2.2.2.2.2) (ordinary_realizes U.full.2.2.1.1 U.full.2.2.1.2 (macBorn α β Z) h _)
/-- **They realize verified sums with error n |K|^(-lam)** among f + 1 parties, at most f corrupt, against each distinguisher that
makes at most n deliveries. -/
theorem vsums_le : LeB deliveries n (0 + (0 + n * ((U.fld.length : Rat)⁻¹) ^ lam)) (vsums f pt inv B U Z L)
    ((simVsums f pt inv B U Z L bad n).on ((Ad.vbox B).on Y)) :=
  (vsums_capped f pt inv B U Z n).trans (capped_realizes U Z h hQ hL hN n)
end Frm.Mac.Vs
