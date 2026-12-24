import Frm.AdPadSum
import Frm.EvVer
namespace Frm.Ad.Pad
open Skel Lean.Grind Arith Frm.Ev
variable {K Pt G₁ G₂ Gt In HX Nm : Type} [Field K] [Mod K G₁] [Mod K G₂] [Mod K Gt] [FinT K] [FinT Pt] [FinT G₁] {pt : Pt → K}
/-- **BLS with the key in G₂ and signatures in G₁**, in one round on shares of degree g, under f ≤ g adaptive corruptions. -/
theorem bls₂_shares (E : Pairing K G₁ G₂ Gt) (gen : Dist K) (g₂ : G₂) (enc : G₂ → In → HX) (nz : ∀ i, pt i ≠ 0)
    (inj : ∀ i j, pt i = pt j → i = j) {f g : Nat} (hf : f ≤ g) (once : Bool) (mk : List Pt → G₂) (ok : List Pt → Prop) {uY : List G₁}
    (hY : uY ≠ []) (T) :
    let F := bls (G₁ := G₁) gen g₂ enc
    let Γ := F.prg (Pt := Pt) (Nm := Nm) once 0
    let B : BoxPar Pt K G₁ := wideBox K 1 g
    let h : Degree K pt B 1 g := wide_degree nz inj
    forgeA ok once (blsVf₂ E g₂ enc) (W.schemeA Γ ok uY (plainSums _ h (stdEarly_fixed gen F.pub (fun _ => .pure 0) mk 0) f)) T ≤
      cma F.alg (blsVf₂ E g₂ enc) uY (toCma ((Std.simStd Γ (pol ok []) mk (fun _ => none) 0 F.sim).absorb
        (toStill Γ ok (·.length ≤ f) (((((plainSim _ _ _ h).left HX G₁).right _ _).comp (W.simA Γ ok B _ _)).absorb T)))) := by
  intro F Γ B h
  have := W.noEcho_cma Γ ok (·.length ≤ f) B (fun _ _ a => a.1.reads) uY
    (shares_sums h (stdEarly_fixed gen F.pub (fun _ => .pure 0) mk 0) hf) F.alg
    (ideal_of_le (stdEarly_le _ _ _ _ _) (F.realizes once 0 (pol ok []) 0 _ mk hY)) (blsVf₂ E g₂ enc) T
  rwa [Rat.add_zero, Rat.add_zero] at this
end Frm.Ad.Pad
