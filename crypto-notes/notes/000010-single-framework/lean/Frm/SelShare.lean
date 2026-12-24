import Frm.SelLms
import Frm.ArrInst
namespace Frm.Pre
open Comp Lean.Grind
variable {K Pk Pp In I V Ch HX HY : Type}

variable [CommRing K] [Mod K V] (S : Sel Pk Pp In I V Ch HX HY)

open Frm.Arr in
/-- **Selection on a dealer of uniform Shamir sharings**, in each valid configuration of depth two but conditional release. -/
theorem sel_dealt {a : Arr} (hv : a.valid = true) (ho : a.cls.once = true) (hf : a.form ≠ .gated) (hd : a.cls.depthOne = false)
    (w : World a) (n : Nat) (h0 : S.v0 = 0) (E : Env a K (I → V) (I → V)) {uY : List HY} (hY : uY ≠ []) {u : List (I → V)}
    (hn : u.Nodup) (hm : ∀ x, x ∈ u) (hV : ∀ lam n, a.eng = .macs lam n → Mac.Indep (E.keys lam) lam) :
    let p := Dl.onDealer w E (S.src _ n) (Dl.preBorn (S.two (Fin a.N)) mkS n) (S.prg (Fin a.N)) uY u (fun e => (hf e).elim)
      fun e => (hf e).elim
    Realizes (err a E 0 + 0) p.R (p.σ.comp (simPre (S.prg _) (target a w) mkS n selSim)) (preRes (S.two _) (target a w) uY) :=
  (sel_pick hv ho hf w n hd S h0 E hY).2 _ u hn hm hV

end Frm.Pre
