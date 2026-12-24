import Frm.PubPreJoin
import Frm.SigPre
import Frm.InvPre
import Frm.KeyJoin
namespace Frm.Pub
open Skel Skel.Dist Comp Lean.Grind Frm.Std Frm.Pre Frm.Key
open Frm.Mod (smul)
variable {K X X' Y Z O O' Pb Pb' In HX HY Pt Sg A C : Type} {δ : Rat}

section ring
variable [CommRing K] [Mod K X] [Mod K X'] [Mod K Y] [Mod K Z] [Mod K O] [Mod K O']
/-- A view with linear pr and enc fits the openings of linear maps. -/
theorem View.fits_lin (V : View Pb' X' O' Pb X O) (h0 : V.pr 0 = 0) (hp : ∀ a b (r : K), V.pr (a + smul r b) = V.pr a + smul r (V.pr b))
    (he : ∀ a b (r : K), V.enc (a + smul r b) = V.enc a + smul r (V.enc b)) (cor : Pt → Bool) (Q : List Pt → Prop) :
    V.Fits (linBox K cor Q) (linBox K cor Q) :=
  ⟨rfl, rfl, h0, fun _ φ h => ⟨fun a b r => by unfold View.fn; simp only [hp]; rw [h.lin, he],
    fun a b e => congrArg V.enc (h.reads _ _ fun g m => congrArg V.pr (e g m))⟩⟩
theorem inr_lin (a b : Z) (r : K) : ((0, a + smul r b) : Y × Z) = (0, a) + smul r (0, b) := Prod.ext (Sig.zero_lin r) rfl

variable (S : Sig.Sigma K X Y In HX HY) (P : Pol Pt) (Q : List Pt → Prop) (n : Nat) {uY : List HY}

variable (enc₂ : Y → Y → Y → In → HX)
def pairZ : Par (X × X) ((Y × Y) × X) := slotPar false fun _ k => ((S.φ k.1, S.φ k.2), 0)
def pairV (K : Type) [CommRing K] [Mod K Y] :
    View ((Y ⊕ List Pt) × Option ((Y × Y) × X)) (X × X) ((Y × Y) × X) (Sig.Pub2 Pt Y) (X × X) X where
  f p := p.1.map id fun W => (W, (p.2.map (·.1)).getD (0, 0))
  pr := id
  enc z := ((0, 0), z)
  dec := (·.2)
  dec_enc _ := rfl
/-- A key and pairs of hidden nonces. -/
noncomputable def pairSrc : Src Pt (Y ⊕ List Pt) (X × X) (SA Pt) ((Y ⊕ List Pt) ⊕ Bool) :=
  stdSrc (S.gen.map fun x => (x, 0)) (fun k => .inl (S.φ k.1)) (fun _ => (unif S.uX).bind fun d => (unif S.uX).map fun e => (d, e)) .inr n
theorem pair_shows : Shows (pairZ S) (pairV K).f (pairV (Pt := Pt) (Y := Y) K).pr (S.gen.map fun x => (x, 0)) (fun k => .inl (S.φ k.1))
    (fun _ => (unif S.uX).bind fun d => (unif S.uX).map fun e => (d, e)) .inr (S.two (Pt := Pt) enc₂) (fun W r => .inr (W, r))
    (fun _ _ k => (S.φ k.1, S.φ k.2)) (fun r => (r, 0)) (Sum.map id (·.1)) :=
  ⟨rfl, fun _ => slotPar_mem _ _ _, fun _ => ⟨_, rfl, fun _ _ _ => rfl⟩, fun _ => (E_map _ _ _).symm,
    fun _ _ _ _ => by simp only [Sig.Sigma.two, E_map, E_bind]; rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
/-- **Two nonces with images opened in preprocessing**, on any MPC layer for a key and pairs of hidden nonces. -/
theorem published_pair (hY : uY ≠ []) {R : Res _ _ A C} {σ} (hR : Realizes δ R σ ((box (linBox K P.cor Q)).on (pairSrc S n)))
    (vf : Sig.Pub2 Pt Y → In → Sg → Prog HX HY Bool) (T) :
    forge P true vf (scheme (Sig.pair S enc₂) P uY (published (pairZ S) (pairV K) (linBox K P.cor Q) (linBox K P.cor Q) R)) T ≤
      preEuf (S.two enc₂) vf uY (toPre ((((((simPublished (pairZ S) (pairV K) (linBox K P.cor Q) (fun r => (r, 0))
        (Sum.map id (·.1)) σ).left HX HY).right _ Unit).comp (simRun (Sig.pair S enc₂) P (linBox K P.cor Q) _ _)).comp
          (simPre (Sig.pair S enc₂) P (fun W r => .inr (W, r)) n (Sig.simOne id))).absorb T)) + δ := by
  have := published_pre (pair_shows S enc₂) ((pairV K).fits_lin rfl (fun _ _ _ => rfl) inr_lin P.cor Q) (lin_reads _ _) P rfl
    (lin_reads _ _) hY Rat.le_refl (Sig.pair_shape S enc₂) (Sig.pair_sim S enc₂ uY) hR vf T
  rwa [Rat.mul_zero, Rat.add_zero] at this
end ring

section ecdsa
open Frm.Inv
variable {G : Type} [Field K] [Mod K G] (u : List K) (g : G) (conv : G → K) (pt : In → HX) (hs : HY → K)
  (P : Pol Pt) (Q : List Pt → Prop) (n : Nat) {uY : List HY}
def ecdsaZ : Par (K × K × K) (G × K) := slotPar false fun _ k => (smul k.1 g, 0)
def ecdsaV (K : Type) [Field K] [Mod K G] :
    View (Inv.Pub Pt G Unit × Option (G × K)) (K × K × K) (G × K) (Inv.Pub Pt G G) (K × K) K where
  f p := match p.1 with | .key y => .key y | .slot W _ => .slot W ((p.2.map (·.1)).getD 0)
  pr := (·.2)
  enc s := (0, s)
  dec := (·.2)
  dec_enc _ := rfl
def hide : Inv.Pub Pt G G → Inv.Pub Pt G Unit | .key y => .key y | .slot W _ => .slot W ()
/-- A key x, and slots (k, k⁻¹, k⁻¹ x) with nothing public. -/
noncomputable def ecdsaSrc : Src Pt (Inv.Pub Pt G Unit) (K × K × K) (Std.SA Pt) (Inv.Pub Pt G Unit ⊕ Bool) :=
  stdSrc ((unif (nz u)).map fun x => (0, x, 0)) (fun x => .key (smul x.2.1 g))
    (fun x => (unif (nz u)).map fun k => (k, k⁻¹, k⁻¹ * x.2.1)) (.slot · ()) n
theorem ecdsa_shows : Shows (ecdsaZ g) (ecdsaV K).f (ecdsaV (Pt := Pt) (G := G) K).pr ((unif (nz u)).map fun x => (0, x, 0))
    (fun x => .key (smul x.2.1 g)) (fun x => (unif (nz u)).map fun k => (k, k⁻¹, k⁻¹ * x.2.1)) (.slot · ())
    (ecdsaTwo (Pt := Pt) u g conv pt hs) .slot (fun _ _ k => smul k.1 g) (fun r => (r, 0)) hide :=
  ⟨rfl, fun _ => slotPar_mem _ _ _, fun _ => ⟨_, rfl, fun _ _ _ => rfl⟩, fun _ => by simp only [ecdsaTwo, E_map]; rfl,
    fun _ _ _ _ => by simp only [ecdsaTwo, E_map]; rfl, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
/-- **ECDSA with R opened in preprocessing**, on any MPC layer for a key and hidden slots. -/
theorem published_ecdsa (hY : uY ≠ []) {R : Res _ _ A C} {σ} (hR : Realizes δ R σ ((box (linBox K P.cor Q)).on (ecdsaSrc u g n)))
    (vf : Inv.Pub Pt G G → In → Sg → Prog HX HY Bool) (T) :
    forge P true vf (scheme (ecdsaP conv pt hs) P uY (published (ecdsaZ g) (ecdsaV K) (linBox K P.cor Q) (linBox K P.cor Q) R)) T ≤
      preEuf (ecdsaTwo u g conv pt hs) vf uY (toPre ((((((simPublished (ecdsaZ g) (ecdsaV K) (linBox K P.cor Q) (fun r => (r, 0))
        hide σ).left HX HY).right _ Unit).comp (simRun (ecdsaP conv pt hs) P (linBox K P.cor Q) _ _)).comp
          (simPre (ecdsaP conv pt hs) P .slot n simS)).absorb T)) + δ := by
  have := published_pre (ecdsa_shows u g conv pt hs) ((ecdsaV K).fits_lin rfl (fun _ _ _ => rfl) inr_lin P.cor Q) (lin_reads _ _) P rfl
    (lin_reads _ _) hY Rat.le_refl (ecdsaP_shape conv pt hs) (ecdsaP_sim u g conv pt hs uY) hR vf T
  rwa [Rat.mul_zero, Rat.add_zero] at this
end ecdsa

end Frm.Pub
