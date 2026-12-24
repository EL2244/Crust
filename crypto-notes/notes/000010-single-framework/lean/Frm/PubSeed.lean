import Frm.PubSeedLazy
import Frm.PubMap
import Frm.PubTop
import Frm.SigTop
import Frm.SigFit
namespace Frm.Pub
open Skel Skel.Prog Skel.Dist Comp Lean.Grind Frm.Sig
variable {K X X' Y In HX HY Pt Pb Pb' A C A' C' : Type} {δ : Rat}

/-- mapSrc as code over the source. -/
def mapAbs (f : Pb' → Pb) (pr : X' → X) (_ : Unit) : (Pt × Nat) ⊕ A → Prog ((Pt × Nat) ⊕ A) (Option (Pb' × X') ⊕ C) ((Option (Pb × X) ⊕ C) × Unit)
  | .inl q => (inL (call q)).map fun a => (.inl (a.map fun z => (f z.1, pr z.2)), ())
  | .inr a => (inR (call a)).map fun c => (.inr c, ())
theorem out_mapSrc (f : Pb' → Pb) (pr : X' → X) (S : Src Pt Pb' X' A C) {α : Type} (T : Prog _ _ α) : Eqv (T.out (mapSrc f pr S).sys)
    ((Prog.coin (.pure ()) fun t => (T.via (mapAbs f pr) t).map Prod.fst).out S.sys) :=
  out_via (S := S.sys) (W := (mapSrc f pr S).sys) _ _ (·.2) (fun G => by simp) (fun s q G => by
    obtain ⟨t, s⟩ := s
    refine Eq.trans ?_ (E_wrap _ _ _ _ _ _).symm
    cases q with
    | inl q => exact Eq.symm ((E_run_map _ _ _ _ _).trans ((call_inL S q s _).trans (by simp only [E_map])))
    | inr q => exact Eq.symm ((E_run_map _ _ _ _ _).trans ((call_inR S q s _).trans (by simp only [E_map])))) T
theorem mapSrc_under (f : Pb' → Pb) (pr : X' → X) {R : Src Pt Pb' X' A' C'} {σ : Simu A' C' A C} {S : Src Pt Pb' X' A C}
    (h : Realizes δ R σ S) : Realizes δ (mapSrc f pr R) σ (mapSrc f pr S) :=
  Le.trans0 (R' := mapSrc f pr (σ.on S)) (fun α T => (h α _).congr (out_mapSrc f pr R T).symm (out_mapSrc f pr _ T).symm)
    (Le.of_map (R := mapSrc f pr (σ.on S)) (R' := σ.on (mapSrc f pr S)) id (fun _ => rfl)
      (fun _ _ _ => by simp only [E_map, id]) fun _ _ _ => rfl)

variable [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY) (n : Nat)
/-- The simulator of shown_seed. -/
noncomputable def simHidden (Pt X Y : Type) [Zero X] (n : Nat) := ((simDrawn Pt Y n).right _ _).comp (simSeed Pt X Y n)
/-- **From hidden nonces to public ones.** The standard source with the images of its nonces opened before the input realizes
the source of the seeded program. -/
theorem shown_seed (hu : S.uX ≠ []) :
    Realizes 0 (mapSrc (seedView Pt X Y).f (seedView Pt X Y).pr ((shown (nonces S) 0).on (hidden S n))) (simHidden Pt X Y n)
      (src S even n) :=
  ((mapSrc_under _ _ ((hidden_drawn S n hu).under _)).trans (shown_drawn S n)).mono (by grind)

variable (P : Pol Pt) (B : BoxPar Pt X (Y × X)) (hc : B.cor = P.cor) (hB : B.Reads) (h0 : B.x0 = 0) {uY : List HY} (hY : uY ≠ [])
  {R : Res (BH Pt (Req Pt (Lab Nat In) X (Y × X) ⊕ Nat) X (Y × X)) (BB (Sig.Pub Pt Y) (Y × X)) A C}
/-- The MPC layer R with the images of the nonces opened before the input, and its simulator. -/
noncomputable abbrev withNonces (R : Res (BH Pt (Req Pt (Lab Nat In) X (Y × X) ⊕ Nat) X (Y × X)) (BB (Sig.Pub Pt Y) (Y × X)) A C) :=
  (narrow (seedView Pt X Y) B.adm).on ((publish (nonces S) B).on R)
noncomputable abbrev simNonces (σ : Simu A C (BN Pt (Req Pt (Lab Nat In) X (Y × X) ⊕ Nat) X (Y × X) ⊕ Std.SA Pt)
    (BD Pt (Req Pt (Lab Nat In) X (Y × X) ⊕ Nat) X (Y × X) ⊕ (Sig.Pub Pt Y ⊕ Bool))) :=
  ((((σ.right _ _).comp (sim (nonces S) B _ _)).right Empty Empty).comp (simNarrow (seedView Pt X Y) _ _)).comp
    ((simHidden Pt X Y n).right _ _)
include hB h0 in
theorem nonces_of (hu : S.uX ≠ []) {σ} (h : Realizes δ R σ ((box B).on (hidden S n))) :
    Realizes δ (withNonces S B R) (simNonces S n B σ) ((box B).on (src S even n)) :=
  ((narrow_of (seedView Pt X Y) (B' := B) ⟨rfl, rfl, rfl, fun _ _ a => a⟩ (publish_of (nonces S) B hB h)).trans
    ((h0 ▸ shown_seed S n hu).under _)).mono (by grind)

include hc hB h0 hY
/-- **A seed on hidden nonces.** On any MPC layer for the standard source, with the images of the nonces opened before the input, forgery is bounded by
key-only forgery. q counts calls of H and activations of signing parties, a counts these activations. -/
theorem published_seeded {pr : Rat} (F : S.Fit pr) {σ} (h : Realizes δ R σ ((box B).on (hidden S n))) (T) {q a : Nat}
    (bH : Budget tH T q) (bA : Budget tA T a) :
    forge P true S.vf (scheme (seeded S) P uY (withNonces S B R)) T ≤
      ko S uY (toKo S P uY n (((((simNonces S n B σ).left HX HY).right _ _).comp (simRun (seeded S) P B _ _)).absorb T)) +
        (a * (q + 1 + a) : Nat) * pr + δ :=
  seeded_engine S P B hc hB h0 n hY F (nonces_of S n B hB h0 F.ne h) T bH bA

end Frm.Pub
