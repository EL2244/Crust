import Frm.DlArr
import Frm.SumStd
namespace Frm.Dl
open Skel Comp Lean.Grind Frm.Arr
variable {K Pb In Sl X X₀ M O Out HX HY A C A₂ C₂ : Type} [CommRing K] [Mod K O] {a : Arr} (w : World a) {uY : List HY} {ε : Rat}
  (hv : a.valid = true)
include hv

/-- **A valid configuration on a dealer, with any scheme reduction.** The errors add. -/
theorem dealt_then [Mod K X] (E : Env a K X O) {Γ : Prg (Fin a.N) Pb In Sl X O HX HY} (hΓ : Fits a K (Lin K) Γ)
    (S : Src (Fin a.N) Pb X A C) (Z : Born S.init S.hon S.adv) {u : List X} (hn : u.Nodup) (hm : ∀ x, x ∈ u)
    (hV : ∀ lam n, a.eng = .macs lam n → Mac.Indep (E.keys lam) lam) (G : a.form = .gated → Gate a K In Sl X O E.pad)
    (hG : ∀ h, a.cls.masked = true → Steerable Γ (G h).kind 0 (G h).mask S) {uM : ∀ h, List (X × (G h).M)}
    (hM : ∀ h, (uM h).Nodup ∧ ∀ x, x ∈ uM h) {F : Res (SH (Fin a.N) In HX) (SB Pb HY) A₂ C₂} {ρ}
    (hF : Realizes ε (ideal Γ (target a w) 0 uY S) ρ F) :
    let p := onDealer w E S Z Γ uY u G uM
    Realizes (err a E 0 + ε) p.R (p.σ.comp ρ) F :=
  Realizes.trans (arrangement_dealt w E S Z hv hΓ hn hm hV G hG hM) hF
/-- **Conditional release with masked steps, on a dealer**: on the standard source with a mask beside each record, forgery is at
most EUF-CMA success plus n ε. -/
theorem masked_dealt [Mod K (X₀ × M)] (hg : a.form = .gated) (E : Env a K (X₀ × M) O) {Γ : Prg (Fin a.N) Pb In Sl (X₀ × M) O HX HY}
    (hΓ : Fits a K (Lin K) Γ) {F : Alg X₀ Pb In Out HX HY} {D mk idx d sim} {μ : Dist M} (hμ : μ.mass = 1) (m0 : M) (n : Nat)
    (hU : uY ≠ []) (hε : 0 ≤ ε) (hs : Std.Shape Γ idx d) (ho : Std.OutSim Γ (Sum.padAlg F μ) (fun k => Sum.both (D k.1) μ) mk idx d uY sim ε)
    (G : Gate a K In Sl (X₀ × M) O E.pad) (hG : Sum.Masked Γ G.kind (Sum.each μ m0 (n + 1)) Sum.beside 0 G.mask)
    {u : List ((X₀ × M) × G.M)} (hn : u.Nodup) (hm : ∀ x, x ∈ u) (vf T) :
    let S := Sum.withMask (Std.stdSrc F.gen F.pub D mk n) (Sum.each μ m0 (n + 1)) Sum.beside
    let Z := maskBorn _ (stdBorn F.gen F.pub D mk n) (Sum.each μ m0 (n + 1)) Sum.beside
    let p := gatedOn a w E Γ uY G (maskDealer w E S Z G u) (maskSim w E S Z G u)
    forge (target a w) Γ.once vf p.R T ≤
      cma F vf uY (Ev.toCma ((p.σ.comp (Std.simStd Γ (target a w) mk idx n sim)).absorb T)) + (0 + n * ε) :=
  Ev.realizes_cma _ _ vf F uY (Realizes.trans (gated_dealt w E _ _ G hv hg hΓ (.inr ⟨_, _, _, _, _, rfl, ⟨hG⟩⟩) hn hm)
    (Sum.masks_sim hμ m0 _ n hU hε hs ho 0)) T

end Frm.Dl
