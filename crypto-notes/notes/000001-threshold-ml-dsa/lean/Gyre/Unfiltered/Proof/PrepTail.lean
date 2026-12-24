import Gyre.Unfiltered.Proof.Base
import Gyre.Unfiltered.Proof.PrepDefs
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.Prepare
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
    (h : Shows (f v) N a) : Shows (Unfiltered.reveal v >>= f) ((List.ofFn v :: ·) <$> N) a := by
  unfold Shows
  rw [whole_reveal]
  exact h.front _

theorem Shows.product {x y : Vec 6 Fq} {f : Vec 6 Fq → Circ Fq α} {N : Coin.P (List (List Fq))} {a : α}
    (h : Shows (f (x * y)) N a) : Shows (Unfiltered.product x y >>= f) (noise N) a := by
  refine (whole_product Coin.call x y f).trans ?_
  unfold noise
  rw [bind_assoc]
  exact Eqv.bind_right fun g _ => h.front _

theorem Shows.differ {u b : Vec 6 Fq} {f : Vec 6 Fq → Circ Fq α} {N : Coin.P (List (List Fq))} {a : α}
    (h : Shows (f (u + b - 2 • (u * b))) N a) : Shows (Unfiltered.differ u b >>= f) (noise N) a := by
  unfold Unfiltered.differ
  rw [bind_assoc]
  exact Shows.product h

theorem Shows.borrow {p u b last : Vec 6 Fq} {f : Vec 6 Fq → Circ Fq α} {N : Coin.P (List (List Fq))} {a : α}
    (h : Shows (f ((2 : Fq)⁻¹ • (p - u + b) + (1 - p) * last)) N a) : Shows (Unfiltered.borrow p u b last >>= f) (noise N) a := by
  unfold Unfiltered.borrow
  rw [bind_assoc]
  exact Shows.product h

theorem tail_shows (xi lam : Vec 5 Fq) (x u r4 r23 : Vec 6 Fq) (ub b : ℕ → Vec 6 Fq) :
    Shows (tail xi lam x u r4 r23 ub b) (tailNoise (x - r23))
      (some ⟨xi, lam, x, carried u r4 (x - r23) ub b, x - r23⟩) := by
  unfold tail tailNoise
  refine .differ (.differ (.differ (.differ (.product (.product (.reveal ?_))))))
  refine .product (.product (.borrow (.borrow (.borrow (.borrow ?_)))))
  exact Shows.pure _

theorem tail_congr (xi lam : Vec 5 Fq) (x u r4 r23 : Vec 6 Fq) {ub ub' b b' : ℕ → Vec 6 Fq}
    (hu : ∀ i < 4, ub i = ub' i) (hb : ∀ i < 23, b i = b' i) :
    tail xi lam x u r4 r23 ub b = tail xi lam x u r4 r23 ub' b' := by
  unfold tail
  rw [hu 0 (by omega), hu 1 (by omega), hu 2 (by omega), hu 3 (by omega), hb 0 (by omega), hb 1 (by omega),
    hb 2 (by omega), hb 3 (by omega), hb 18 (by omega), hb 19 (by omega), hb 20 (by omega), hb 21 (by omega),
    hb 22 (by omega)]

end Gyre.Unfiltered.Prepare
