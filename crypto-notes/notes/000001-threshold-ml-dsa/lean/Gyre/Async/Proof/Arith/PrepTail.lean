import Gyre.Async.Proof.Arith.Base
import Gyre.Async.Proof.Arith.PrepDefs
open Common Common.Coin

noncomputable section
namespace Gyre.Async.Arith.Prepare
open Classical Finset

variable {α : Type}

attribute [local irreducible] Coin.unif

def Shows (c : Circ Fq α) (N : Coin.P (List (List Fq))) (a : α) : Prop :=
  Eqv (whole Coin.call c) (N >>= fun l => pure (l, a))

theorem Shows.pure (a : α) : Shows (Pure.pure a) (Pure.pure []) a := Eqv.refl _

theorem Shows.front {c : Circ Fq α} {N : Coin.P (List (List Fq))} {a : α} (h : Shows c N a) (v : List Fq) :
    Eqv ((fun r => (v :: r.1, r.2)) <$> whole Coin.call c) ((v :: ·) <$> N >>= fun l => Pure.pure (l, a)) := by
  refine (Eqv.map h _).trans (Eqv.of_eq ?_)
  rw [map_bind, bind_map_left]
  rfl

theorem Shows.reveal {v : Vec 6 Fq} {f : Vec 6 Fq → Circ Fq α} {N : Coin.P (List (List Fq))} {a : α}
    (h : Shows (f v) N a) : Shows (Arith.reveal v >>= f) ((List.ofFn v :: ·) <$> N) a := by
  unfold Shows
  rw [whole_reveal]
  exact h.front _

theorem Shows.product {x y : Vec 6 Fq} {f : Vec 6 Fq → Circ Fq α} {N : Coin.P (List (List Fq))} {a : α}
    (h : Shows (f (x * y)) N a) : Shows (Arith.product x y >>= f) (noise N) a := by
  refine (whole_product Coin.call x y f).trans ?_
  unfold noise
  rw [bind_assoc]
  exact Eqv.bind_right fun g _ => h.front _

theorem Shows.differ {u b : Vec 6 Fq} {f : Vec 6 Fq → Circ Fq α} {N : Coin.P (List (List Fq))} {a : α}
    (h : Shows (f (u + b - 2 • (u * b))) N a) : Shows (Arith.differ u b >>= f) (noise N) a := by
  unfold Arith.differ
  rw [bind_assoc]
  exact Shows.product h

end Gyre.Async.Arith.Prepare
