import Prob.AskAll
import Lang.Base
import Quant.Tools
/-! The value of a mapped program. -/
namespace MlDsa.Quant
open Skel Skel.Q Skel.Dist Classical
variable {V W R Y T Sp α : Type} [Add V] [Add W] [FinSum.FinT Y]

theorem ev_map {X β γ : Type} [DecidableEq X] {G : Reg X Y} (h : X → Y) (g : γ → Rat) (f : β → γ) (U : QP G X Y β) (v : G.V) :
    ev h g (U.map f) v = ev h (fun a => g (f a)) U v := ev_bind_ofProg h g U (fun a => .ret (f a)) v
end MlDsa.Quant
