import Frm.KeyWide
import Frm.ArrAdd
namespace Frm.Key
open Skel Comp Lean.Grind Frm.Pub
variable {K Pb In Sl X O HX HY A C A' C' : Type} [CommRing K] [Mod K X] [Mod K O] {δ : Rat}

/-- **A configuration with a resharing below, for any target of openings.** -/
theorem arrangement_reshared_any {a : Arr.Arr} {w : Arr.World a} {Γ : Prg (Fin a.N) Pb In Sl X O HX HY} {uY : List HY}
    {E : Arr.Env a K X (X × O)} (hv : a.valid = true) (ho : Arr.Feat.opens ∈ a.form.needs) (hΓ : Arr.Fits a K (Lin K) Γ)
    {D : Dist X} (hD : Flip K D) (p : Pb) (nw : Fin a.N → Bool) {S : Src (Fin a.N) Pb X A C} {Y : Src (Fin a.N) Pb (Fin a.N → X) A' C'} {τ}
    (hY : Realizes δ Y τ ((Lss.deal (Arr.sh a w E) (Arr.cor a w) 0).on ((masked D p).on S))) :
    (Arr.formOn a w Γ uY (Arr.par a w K (Arr.Big a))
      ⟨_, _, reshWide K id (Arr.cor a w) nw (Arr.Big a) (Arr.opener a w E ((masked D p).on S) Y τ).R,
        (((((Arr.opener a w E ((masked D p).on S) Y τ).σ.left _ _).right _ _).comp
          (simResh (Code.inl (K := K)) D (Arr.cor a w) nw (Arr.Big a) A C)).right _ _).comp (simNarrow (wide K Pb O id) _ _)⟩).Ok
      (Arr.err a E δ) (ideal Γ (Arr.pol a w) 0 uY (movedT nw S)) :=
  Arr.formOn_ok (B := Arr.par a w K (Arr.Big a)) hv hΓ rfl (Arr.reads a w _)
    (reshare_any p (Arr.cor a w) nw (Arr.Big a) (Arr.big_honest hv ho) hD (Arr.opener_valid hv ho hY))

end Frm.Key
