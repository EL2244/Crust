import Gyre.Async.Proof.Arith.Base3
import Gyre.Async.Proof.Arith.PrepDefs
open Common Common.Coin

noncomputable section
namespace Gyre.Async.Arith.Prepare
open Classical Finset

variable {α β : Type}

attribute [local irreducible] Coin.unif box

theorem cons_bind (v : List Fq) (s : Coin.P α) (f : α → Coin.P (List (List Fq) × β)) :
    cons v (s >>= f) = s >>= fun a => cons v (f a) := by
  unfold cons
  rw [map_bind]

theorem Eqv.cons {p p' : Coin.P (List (List Fq) × β)} (h : Eqv p p') (v : List Fq) : Eqv (Prepare.cons v p) (Prepare.cons v p') :=
  h.map _

abbrev Masks := Vec 5 Fq × Vec 6 Fq × Vec 5 Fq × Vec 6 (ZMod 16)

end Gyre.Async.Arith.Prepare
