import Frm.PubMap
import Frm.KeyPre
import Frm.Joins
namespace Frm.Key
open Skel Skel.Dist Comp Classical Lean.Grind Frm.Std Frm.Pub
variable {Pt Pb L X X' O A C A' C' K : Type} [CommRing K] [Mod K X] [Mod K X'] [Mod K O] {δ ε : Rat}

/-- The layer opens values of X' beside the targets in O, and the records above are read through pr. -/
def wide (K : Type) [CommRing K] [Mod K X'] (Pb O : Type) (pr : X' → X) : View Pb X' (X' × O) Pb X O :=
  ⟨id, pr, fun o => (0, o), (·.2), fun _ => rfl⟩
theorem wide_fits {pr : X' → X} (h : ∀ a b (r : K), pr (a + Mod.smul r b) = pr a + Mod.smul r (pr b)) (cor : Pt → Bool) (Q) :
    (wide K Pb O pr).Fits (linBox K cor Q) (linBox K cor Q) where
  cor := rfl
  Q := rfl
  x0 := add_cancel K (c := pr 0) (by
    have := h 0 0 1
    rw [Mod.one_smul, Mod.one_smul, Mod.zero_add (K := K)] at this
    exact this.symm.trans (Mod.zero_add (K := K) _).symm)
  adm G φ a := ⟨fun u v r => Prod.ext
      (by show (0 : X') = 0 + Mod.smul r 0; rw [Lss.smul_zero, add_zero K])
      (by show φ (fun g => pr _) = φ _ + Mod.smul r (φ _); simp only [h]; exact a.lin (fun g => pr (u g)) (fun g => pr (v g)) r),
    fun u v e => congrArg (_, ·) (a.reads _ _ fun g m => congrArg pr (e g m))⟩

theorem map_id (S : Src Pt Pb X A C) : Le 0 (mapSrc id id S) S :=
  Le.of_map' (R := S) (R' := mapSrc id id S) id (fun _ => rfl) (fun s q G => (E_map _ _ _).trans (E_congr _ fun r => by cases r.1 <;> rfl))
    fun _ _ _ => rfl
omit [Mod K X] [Mod K X'] in
/-- The image of a standard source is the standard source of the images. -/
theorem map_std {pr : X' → X} {gen : Dist X'} {D' : X' → Dist X'} {D : X → Dist X} (hD : ∀ k, Eqv (D (pr k)) ((D' k).map pr))
    (pub : X → Pb) (mk : List Pt → Pb) (n : Nat) :
    Le 0 (mapSrc id pr (stdSrc gen (fun k => pub (pr k)) D' mk n)) (stdSrc (gen.map pr) pub D mk n) := by
  refine Le.of_map (R := mapSrc id pr (stdSrc gen (fun k => pub (pr k)) D' mk n)) (R' := stdSrc (gen.map pr) pub D mk n)
    (fun s => ⟨pr s.k, s.given, fun g => (s.slot g).map fun z => (z.1, pr z.2), s.handed⟩)
    (fun G => (E_map2 _ _ _ _).trans (by simp only [stdSrc, E_map]; rfl)) (fun s ⟨i, g⟩ G => ?_) fun s q G => ?_
  · refine (E_pure _ _).trans (Eq.trans ?_ ((E_map _ _ _).trans (E_pure _ _)).symm)
    cases g <;> dsimp only <;> split <;> simp [Function.comp_def] <;> rfl
  · cases q with
    | pub => exact (E_pure _ _).trans (E_pure _ _).symm
    | give i => exact (E_pure _ _).trans (E_pure _ _).symm
    | new g W =>
      simp only [stdSrc, Option.map_eq_none_iff]; split
      · refine (E_map _ _ _).trans (((hD _ _).trans (E_map _ _ _)).trans (Eq.trans ?_ (E_map _ _ _).symm))
        refine E_congr _ fun x => congrArg (fun u => G (_, ⟨_, _, u, _⟩)) (funext fun j => ?_)
        unfold put; dsimp only; split <;> rfl
      · exact (E_pure _ _).trans (E_pure _ _).symm
    | hand g i =>
      have : (∃ z, (s.slot g).map (fun z => (z.1, pr z.2)) = some z ∧ i ∈ z.1) ↔ ∃ z, s.slot g = some z ∧ i ∈ z.1 := by
        cases s.slot g <;> simp
      simp only [stdSrc, this]; split <;> exact (E_pure _ _).trans (E_pure _ _).symm

/-- The parties of the resharing over a layer that opens values of X' and targets in O, under programs with targets in O. -/
noncomputable def reshWide (K : Type) [CommRing K] [Mod K X] [Mod K X'] [Mod K O] (pr : X' → X) (cor nw : Pt → Bool) (Q : List Pt → Prop)
    (R : Res (BH Pt (RL Pt (Req Pt L X O) X' (X' × O)) X' (X' × O)) (BB Pb (X' × O)) A' C') :=
  (narrow (wide K Pb O pr) (Lin K)).on (withResh (Code.inl (K := K)) cor nw Q R)

variable {M : Dist X} (p : Pb) (cor nw : Pt → Bool) (Q : List Pt → Prop)
section
variable (hQ : ∀ W, Q W → ∃ j ∈ W, cor j = false)
include hQ
/-- **Resharing for any target of openings**: the difference of key and mask opens in the module of the values. -/
theorem reshare_any (hM : Flip K M) {S : Src Pt Pb X A C} {R : Res (BH Pt (RL Pt (Req Pt L X O) X (X × O)) X (X × O)) (BB Pb (X × O)) A' C'} {σ}
    (h : Realizes δ R σ ((box (linBox K cor Q)).on ((masked M p).on S))) :
    Realizes δ (reshWide K id cor nw Q R)
      (((((σ.left _ _).right _ _).comp (simResh (Code.inl (K := K)) M cor nw Q A C)).right _ _).comp (simNarrow (wide K Pb O id) _ _))
      ((box (linBox K cor Q)).on (movedT nw S)) :=
  Le.trans0 (narrow_of _ (wide_fits (fun _ _ _ => rfl) cor Q) (reshare_moves Code.inl hM p cor nw Q hQ h))
    (Le.simu _ (Le.proto _ (map_id _)))
/-- **The same on a standard source whose values are the images of a finite module X'.** -/
theorem reshare_image {M : Dist X'} (hM : Flip K M) {pr : X' → X} (hp : ∀ a b (r : K), pr (a + Mod.smul r b) = pr a + Mod.smul r (pr b))
    {gen : Dist X'} {D' : X' → Dist X'} {D : X → Dist X} (hD : ∀ k, Eqv (D (pr k)) ((D' k).map pr)) {pub : X → Pb} {mk : List Pt → Pb} {n : Nat}
    {R : Res (BH Pt (RL Pt (Req Pt L X O) X' (X' × O)) X' (X' × O)) (BB Pb (X' × O)) A' C'} {σ}
    (h : Realizes δ R σ ((box (linBox K cor Q)).on ((masked M p).on (stdSrc gen (fun k => pub (pr k)) D' mk n)))) :
    Realizes δ (reshWide K pr cor nw Q R)
      ((((((σ.left _ _).right _ _).comp (simResh (Code.inl (K := K)) M cor nw Q _ _)).comp ((simStdMoved Pb nw).right _ _)).right _ _).comp
        (simNarrow (wide K Pb O pr) _ _))
      ((box (linBox K cor Q)).on (stdSrc (gen.map pr) pub D mk n)) :=
  Le.trans0 (narrow_of _ (wide_fits hp cor Q) (reshare_std Code.inl hM p cor nw Q hQ h)) (Le.simu _ (Le.proto _ (map_std hD pub mk n)))
end
variable {In Sl Out HX HY : Type} (P : Pol Pt) (hQ : ∀ W, Q W → ∃ j ∈ W, P.cor j = false)
include hQ
/-- **The bound on forgery after a resharing, for any target of openings.** -/
theorem reshare_any_cma {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {D mk idx d} {uY : List HY} {sim} (hM : Flip K M)
    (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (hs : Shape Γ idx d) (h : OutSim Γ F D mk idx d uY sim ε)
    {R : Res (BH Pt (RL Pt (Req Pt (Lab Sl In) X O) X (X × O)) X (X × O)) (BB Pb (X × O)) A' C'} {σ}
    (hR : Realizes δ R σ ((box (linBox K P.cor Q)).on ((masked M p).on (stdSrc F.gen F.pub D mk n))))
    (vf : Pb → In → Out → Prog HX HY Bool) (T) :
    forge P Γ.once vf (scheme Γ P uY (reshWide K id P.cor nw Q R)) T ≤ cma F vf uY (Ev.toCma
      ((((((((((((σ.left _ _).right _ _).comp (simResh (Code.inl (K := K)) M P.cor nw Q _ _)).right _ _).comp (simNarrow (wide K Pb O id) _ _)).comp
        ((simStdMoved Pb nw).right _ _)).left HX HY).right _ _).comp (simRun Γ P (linBox K P.cor Q) _ _)).comp
        (simStd Γ P mk idx n sim))).absorb T)) + (δ + n * ε) :=
  Ev.engine_cma P (linBox K P.cor Q) rfl (lin_reads _ _) n hY hε hs h
    (((reshare_any p P.cor nw Q hQ hM hR).trans ((moved_std _ _ D mk n nw).under _)).mono (le_of_eq' (Rat.add_zero δ))) vf T
/-- The same for programs with public presignatures. -/
theorem reshare_any_pre {Pp Sg : Type} {Γ : Prg Pt Pb In Nat X O HX HY} {F : Pre.Two X Pb Pp In Out HX HY} {mk d} {uY : List HY} {sim}
    (hM : Flip K M) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) (hs : Pre.Shape Γ d) (h : Pre.FinSim Γ F mk d uY sim ε)
    {R : Res (BH Pt (RL Pt (Req Pt (Lab Nat In) X O) X (X × O)) X (X × O)) (BB Pb (X × O)) A' C'} {σ}
    (hR : Realizes δ R σ ((box (linBox K P.cor Q)).on ((masked M p).on (Pre.preSrc F mk n))))
    (vf : Pb → In → Sg → Prog HX HY Bool) (T) :
    forge P true vf (scheme Γ P uY (reshWide K id P.cor nw Q R)) T ≤ Pre.preEuf F vf uY (Pre.toPre
      ((((((((((((σ.left _ _).right _ _).comp (simResh (Code.inl (K := K)) M P.cor nw Q _ _)).right _ _).comp (simNarrow (wide K Pb O id) _ _)).comp
        ((simPreMoved Pb Pp nw).right _ _)).left HX HY).right _ _).comp (simRun Γ P (linBox K P.cor Q) _ _)).comp
        (Pre.simPre Γ P mk n sim))).absorb T)) + (δ + n * ε) :=
  Pre.engine_pre P (linBox K P.cor Q) rfl (lin_reads _ _) n hY hε hs h
    (((reshare_any p P.cor nw Q hQ hM hR).trans ((moved_pre F mk n nw).under _)).mono (le_of_eq' (Rat.add_zero δ))) vf T

end Frm.Key
