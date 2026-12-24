import Frm.MacMixTop
import Frm.DlTop
namespace Frm.Mac.Vs
open Skel Skel.Dist Lean.Grind Frm.Lss Frm.Sum Frm.Dl
open Comp (Res Realizes)
variable {Pt K Pb L X O A C A' C' : Type} {lam N : Nat} (sum : L → Bool)

section
variable [CommRing K] [Mod K X] [Mod K O]
/-- The layer for verified sums and openings with all keys from one distribution. -/
noncomputable def engineMB (B : BoxPar Pt X O) (n : Nat) (Ω : Dist (Al Pt K)) (D : Dist (Be Pt X lam))
    (R : Al Pt K → Be Pt X lam → Res (GH Pt (Req Pt L X O) (Au Pt lam X) (Au Pt lam O)) (BB Pb (Au Pt lam O)) A C) :=
  mix Ω fun α => mix D fun β => (partiesM sum B n α β).on ((R α β).par (tags B.cor (Req Pt L X O)))
theorem mixB_of (B : BoxPar Pt X O) (hL : Linear K B) (hN : ∀ G φ, B.adm G φ → ∀ g ∈ G, g < N) {Ω : Dist (Al Pt K)} {ε : Rat}
    (hG : Sound' O Ω lam ε) (hε : 0 ≤ ε) (hs : Splits B.cor Ω) {D : Dist (Be Pt X lam)} (hD : Flat' K D N) (n : Nat)
    (Z : Src Pt Pb X A C) {δ : Rat} (hδ : 0 ≤ δ) {R : Al Pt K → Be Pt X lam → Res _ _ A' C'} {τ}
    (h : ∀ α β, Realizes δ (R α β) τ ((gbox (highB K lam B) (lowQ B)).on (macSrc α β Z))) :
    Realizes (δ + n * ε) (engineMB sum B n Ω D R)
      (drawn Ω fun a0 => ((τ.left _ _).right _ _).comp (simM sum B.cor n a0 D A C)) ((Ad.W.mbox sum B).on Z) :=
  Comp.Le.zero_trans (R' := mix Ω fun a0 => engineM sum B n a0 Ω D R) (fun _ T g _ => by
      simp only [engineMB, engineM, out_mix, Rat.add_zero]
      exact le_of_eq' (hs fun α => D.E fun β => (T.out ((partiesM sum B n α β).on ((R α β).par (tags B.cor (Req Pt L X O)))).sys).E g))
    (mix_drawn (Rat.add_nonneg hδ (Rat.mul_nonneg Rat.natCast_nonneg hε)) Ω fun a0 => mix_of B sum a0 Z hL hN hG hε hD n hδ h)
end

variable {F : Type} [Field F] [Mod F X] [Mod F O] (f : Nat) (pt inv : Pt → F) (B : BoxPar Pt X O)
  (U : Lists Pt F X O lam N) {Y : Src Pt Pb X A C} (Z : Born Y.init Y.hon Y.adv) (n : Nat)
/-- **Verified sums and openings with no ideal dealing**: keys, values β and shares from the ordinary dealer, pairwise pads, tags,
and a cap of n deliveries of sums. -/
noncomputable def mixed := engineMB sum B n (alLaw U.pts U.fld lam) (beLaw (K := F) U.bet) fun α β =>
  padEnginePair (L := Req Pt L X O) (sham f pt inv []) (coOf (sham f pt inv [])) (highB F lam B) (lowQ B) (unif U.out)
    (ordinary f pt inv B.cor U.aux (macBorn α β Z))
noncomputable def simMixed (bad : List Pt) := drawn (alLaw U.pts U.fld lam) fun a0 =>
  ((((padPair F B.cor (unif U.out) _ _ _ _).comp (((((simO F f B.cor U.aux Z.born).left _ _).left _ _).right _ _).comp
    (padSim (sham f pt inv bad) (coOf (sham f pt inv [])) B.cor (unif U.out) A C))).left _ _).right _ _).comp
    (simM sum B.cor n a0 (beLaw (K := F) U.bet) A C)
variable {f pt inv B}
/-- **They realize verified sums and openings with error n |F|^(-lam)** among 2f + 1 parties, at most f corrupt. -/
theorem mix_ordinary {bad : List Pt} (h : Few f pt inv bad B.cor) (hQ : ∀ W, B.Q W → Big (2 * f + 1) W) (hL : Linear F B)
    (hN : ∀ G φ, B.adm G φ → ∀ g ∈ G, g < N) :
    Realizes (0 + n * ((U.fld.length : Rat)⁻¹) ^ lam) (mixed sum f pt inv B U Z n) (simMixed sum f pt inv B U Z n bad)
      ((Ad.W.mbox sum B).on Y) :=
  mixB_of sum B hL hN (sound_unif free_field U.full.1.1 U.full.1.2 U.full.2.1.1) (Rat.pow_nonneg (Comp.natInv_nonneg _))
    (alLaw_splits B.cor _ (List.ne_nil_of_mem (U.full.2.1.2 0))) (flat_be U.full.2.2.2.1.1 U.full.2.2.2.1.2) n Y Rat.le_refl
    fun α β => padsPair_of (sham f pt inv bad) (coOf (sham f pt inv bad)) (highB F lam B) (lowQ B) h.hides (h.quorum hQ)
      (fun _ _ x => x) (shamir_sums (fun i j e _ => h.dif i j e) fun _ ⟨r, e, q⟩ => by
        subst e; exact ⟨rfl, (hQ _ q).1, 0, fun _ _ => rfl, Nat.le_trans (by omega) (hQ _ q).2⟩)
      (flat_unif U.out U.full.2.2.2.2.1 U.full.2.2.2.2.2) (ordinary_realizes U.full.2.2.1.1 U.full.2.2.1.2 (macBorn α β Z) h _)
end Frm.Mac.Vs
