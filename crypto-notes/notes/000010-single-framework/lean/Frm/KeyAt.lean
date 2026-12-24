import Frm.KeyDerive
import Frm.KeyPoolPre
import Frm.StdKeyAt
namespace Frm.Key
open Skel Comp Lean.Grind Frm.Std
variable {Pt Pb In Sl X O Out HX HY Tw : Type} {ε : Rat}

/-- **Derived keys, key by key**, with one simulator for all keys. -/
theorem derive_realizes_key (K : Type) [CommRing K] [Mod K X] {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {D : Dist X}
    {mk idx d uY sim} (hs : Shape Γ idx d) {τ : Tw → X}
    (h : ∀ k w, F.gen.Supp k → OutSim Γ (F.at (k + τ w)) (fun _ => D) mk idx d uY sim ε) {dp : Tw → Pb → Pb} (hp : ∀ k w, F.pub (k + τ w) = dp w (F.pub k))
    (P : Pol Pt) (x0 : X) (n : Nat) (hY : uY ≠ []) (hε : 0 ≤ ε) {k : X} (h0 : F.gen.Supp k) :
    Realizes (n * ε) (ideal (derive K Γ τ dp) P x0 uY (stdSrc (.pure k) F.pub (fun _ => D) mk n))
      (simStd (derive K Γ τ dp) P mk idx n fun a p m => sim a (onHead (dp m.1) p) m.2) (((related K F τ).at k).res P Γ.once uY) :=
  sim_realizes_key (F := related K F τ) P x0 n hY hε (derive_shape K hs τ dp) (derive_outSim K hs h hp) h0

end Frm.Key
