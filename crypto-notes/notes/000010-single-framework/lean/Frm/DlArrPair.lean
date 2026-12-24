import Frm.PadsPairQuad
import Frm.DlArr
namespace Frm.Dl
open Skel Skel.Dist Comp Lean.Grind Frm.Arr
variable {K Pb In Sl X O HX HY A C : Type} [CommRing K] [Mod K X] [Mod K O] {a : Arr} (w : World a) (E : Env a K X O)
  (S : Src (Fin a.N) Pb X A C) (Z : Born S.init S.hon S.adv) {Γ : Prg (Fin a.N) Pb In Sl X O HX HY} {uY : List HY}
  (hv : a.valid = true) (hΓ : Fits a K (Lin K) Γ)
include hv hΓ

/-- **One sum on a dealer of shares and of pairwise values for the pads** realizes the ideal execution with error 0. -/
theorem sum_paired (e : a.form = .sum) {u : List X} (hn : u.Nodup) (hm : ∀ x, x ∈ u) :
    Realizes 0 (Sum.schemeS Γ Sum.first (pol a w) uY (Sum.padEnginePair (sh a w E) (Sum.coOf (sh a w E)) (par a w K fun _ => False)
        (Plain a) E.pad (dealerG (sh a w E) (cor a w) (Lss.coins K (unif u) a.deg) Z)))
      (Sum.simAll Γ Sum.first (pol a w) (par a w K fun _ => False) (Plain a) (.pure Γ.o0) ((Sum.padPair K (cor a w) E.pad _ _ _ _).comp
        (((((simG _ (cor a w) (Lss.coins K (unif u) a.deg) Z.born).left _ _).left _ _).right _ _).comp
          (Sum.padSim (sh a w E) (Sum.coOf (sh a w E)) (cor a w) E.pad A C))))
      (ideal Γ (pol a w) 0 uY S) := by
  obtain ⟨few, s⟩ := Arr.secure hv
  rw [e] at s
  exact Sum.sum_once Γ (pol a w) (hΓ.once.trans s.2.1) hΓ.local (par a w K fun _ => False) rfl (reads a w _) (Plain a) uY
    (Sum.padsPair_of _ _ (par a w K fun _ => False) (Plain a) (hides a w E few) (fun _ h => h.elim) (fun _ _ h => h)
      (Sum.shamir_sums (fun i j n _ => E.apart i j n) fun x h => ⟨h.1, h.2.1, 0, fun _ _ => rfl, Nat.le_trans s.2.2.2 h.2.2⟩)
      (E.flat s.2.2.1) (dealt w E few hn hm S Z))
/-- **Conditional release on a dealer of values, masks and pairwise values for the pads** realizes the ideal execution with
error 0. -/
theorem gated_paired (e : a.form = .gated) (G : Gate a K In Sl X O E.pad) (hG : Steerable Γ G.kind 0 G.mask S)
    {u : List (X × G.M)} (hn : u.Nodup) (hm : ∀ x, x ∈ u) :
    letI := G.mod
    let Q := Sum.GateSets G.V G.at' (fun _ => 0) (fun _ => a.deg) G.set
    Realizes 0 (Sum.schemeS Γ G.kind (pol a w) uY (Sum.gateEnginePair G.V G.at' (sh a w E) (Sum.coM (sh a w E))
        (par a w K fun _ => False) Q (maskDealer w E S Z G u)))
      (((((Sum.quadPairAll K (cor a w) E.pad _ _).right _ _).left _ _).right _ _).comp
        (gatedOn a w E Γ uY G (maskDealer w E S Z G u) (maskSim w E S Z G u)).σ)
      (ideal Γ (target a w) 0 uY S) := by
  letI := G.mod
  have s := (Arr.secure hv).2
  rw [e] at s
  exact ((((Sum.gatePair_realizes_all G.V G.at' (sh a w E) (Sum.coM (sh a w E)) (par a w K fun _ => False) _ (E.flat s.2.2.1)
    (fun _ q => q.1) _).parL _).under _).trans (gated_dealt w E S Z G hv e hΓ hG hn hm)).mono (le_of_eq' (Rat.add_zero 0))

end Frm.Dl
