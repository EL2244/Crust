import Gyre.Async.Proof.Arith.Base3
open Common.Coin

noncomputable section
namespace Gyre.Async.Arith.Ahead
open Classical

variable {T β γ : Type}

theorem pass {d d' : P T} (e : P γ) (K : γ → T → P β) (h : ∀ a, Eqv (d >>= K a) (d' >>= K a)) :
    Eqv (d >>= fun c => e >>= fun a => K a c) (d' >>= fun c => e >>= fun a => K a c) :=
  (Eqv.comm d e fun c a => K a c).trans <|
    (Eqv.bind_right fun a _ => h a).trans (Eqv.comm d' e fun c a => K a c).symm

end Gyre.Async.Arith.Ahead
