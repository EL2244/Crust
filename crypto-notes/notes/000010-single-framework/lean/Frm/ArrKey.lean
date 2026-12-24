import Frm.ArrInst
import Frm.StdKeyAt
namespace Frm.Arr
open Lean.Grind
section
variable {K Pb Pp In Sl X O Out HX HY : Type} [CommRing K] [Mod K X] [Mod K O] {a : Arr} (hv : a.valid = true) (hf : a.form ≠ .gated)
  (w : World a) (E : Env a K X O) {uY : List HY} {ε : Rat} (n : Nat) (hU : uY ≠ []) (hε : 0 ≤ ε) {k : X}
include hv hU hε
/-- **A configuration realizes the scheme key by key**, with one simulator that does not depend on the key. -/
theorem gives_key {Γ : Prg (Fin a.N) Pb In Sl X O HX HY} (hΓ : Fits a K (Lin K) Γ) {F : Alg X Pb In Out HX HY} {D mk idx d sim}
    (hs : Std.Shape Γ idx d) (ho : Std.OutSim Γ F D mk idx d uY sim ε) (hk : F.gen.Supp k) :
    Gives a hf w E Γ uY (Std.stdSrc (.pure k) F.pub D mk n) (n * ε) (Std.simStd Γ (target a w) mk idx n sim)
      ((F.at k).res (target a w) Γ.once uY) :=
  gives hv hΓ (Std.sim_realizes_key _ 0 n hU hε hs ho hk)
/-- The same for the scheme with presignatures. -/
theorem gives_pre_key {Γ : Prg (Fin a.N) Pb In Nat X O HX HY} (hΓ : Fits a K (Lin K) Γ) {F : Pre.Two X Pb Pp In Out HX HY} {mk d sim}
    (hs : Pre.Shape Γ d) (ho : Pre.FinSim Γ F mk d uY sim ε) (hk : F.gen.Supp k) :
    Gives a hf w E Γ uY (Pre.preSrc (F.at k) mk n) (n * ε) (Pre.simPre Γ (target a w) mk n sim) (Pre.preRes (F.at k) (target a w) uY) :=
  gives hv hΓ (Pre.pre_realizes_key _ 0 n hU hε hs ho hk)
end
end Frm.Arr
