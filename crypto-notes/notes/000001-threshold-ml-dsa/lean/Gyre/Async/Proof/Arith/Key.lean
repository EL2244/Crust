import Gyre.Async.Proof.Arith.KeyTrits
open Common Common.Coin

noncomputable section
namespace Gyre.Async.Arith
open Classical Finset

namespace Key
variable {α β : Type} {n : ℕ}

theorem next_pure (H : Bytes → Coin.P Out) (a : α) : next H (pure a : Circ Fq α) = pure ([], .ret a) := rfl
theorem next_fresh (H : Bytes → Coin.P Out) (f : (Fin n → Fq) → Circ Fq β) :
    next H (fresh n >>= f) = Coin.unif (Fin n → Fq) >>= fun v => next H (f v) := rfl
theorem next_reveal (H : Bytes → Coin.P Out) (v : Fin n → Fq) (f : (Fin n → Fq) → Circ Fq β) :
    next H (reveal v >>= f) = pure (List.ofFn v, f v) := rfl
theorem next_multiply (H : Bytes → Coin.P Out) (x y l : Fin n → Fq) (f : (Fin n → Fq) → Circ Fq β) :
    next H (multiply x y l >>= f) = pure (List.ofFn (x * y - l), f (x * y - l)) := rfl

theorem nth_mul (x y : Fin n → Fq) (i : ℕ) : nth (x * y) i = nth x i * nth y i := by
  unfold nth
  split_ifs <;> simp

def keyFrom (A : Mat) (a : Fin 5640 → Fq) : Option (Vec 5 Fq × Vec 6 Fq) :=
  ((passing 5632 fun i => a i * (a i * a i) ≠ 0).map fun place (i : Fin 5632) => tritOf (nth a (place i))).map (keyOf A)

attribute [local irreducible] Coin.unif passing List.ofFn

theorem setup_eq (A : Mat) : setup A = Coin.unif (Fin 5640 → Fq) >>= fun a => Coin.unif (Fin 5640 → Fq) >>= fun l =>
    pure ([List.ofFn (a * a - l), List.ofFn fun i => a i * (a i * a i)], keyFrom A a) := by
  simp only [setup, keygen, product, bind_assoc, pure_bind, next_fresh, next_multiply]
  refine bind_congr fun a => bind_congr fun l => ?_
  have h2 : (fun i => (a * a - l) i • (1 : Fq) + l i) = a * a := by
    funext i
    simp
  have h3 : a * (a * a) - 0 = a * (a * a) := sub_zero _
  have h4 : (passing 5632 fun i => a i * (a i * a i) ≠ 0) = passing 5632 fun i => (a * (a * a)) i ≠ 0 := rfl
  simp only [h2, h3, keyFrom, h4]
  cases passing 5632 fun i => (a * (a * a)) i ≠ 0 with
  | none => simp only [next_pure, pure_bind, Option.map_none]; rfl
  | some place =>
    have ht (i : ℕ) : (1898495 : Fq)⁻¹ • ((nth (a * (a * a)) i ^ 1862315)⁻¹ • nth a i -
        (nth (a * (a * a)) i ^ 1862315)⁻¹ ^ 2 • nth (a * a) i) = tritOf (nth a i) := by
      simp only [nth_mul, tritOf, smul_eq_mul]
    have hc (c : ℕ) (hc : c < 2816) : coefOf (fun i : Fin 5632 => tritOf (nth a (place i))) c =
        3 • tritOf (nth a (place (2 * c))) + tritOf (nth a (place (2 * c + 1))) := by
      rw [coefOf, nth_lt _ (show 2 * c < 5632 by omega), nth_lt _ (show 2 * c + 1 < 5632 by omega)]
    have hs1 : (fun c : Fin (5 * 256) => coefOf (fun i : Fin 5632 => tritOf (nth a (place i))) c) = fun c =>
        3 • tritOf (nth a (place (2 * c.val))) + tritOf (nth a (place (2 * c.val + 1))) :=
      funext fun c => hc c (by have := c.2; omega)
    have hs2 : (fun c : Fin (6 * 256) => coefOf (fun i : Fin 5632 => tritOf (nth a (place i))) (1280 + c)) = fun c =>
        3 • tritOf (nth a (place (2 * (1280 + c.val)))) + tritOf (nth a (place (2 * (1280 + c.val) + 1))) :=
      funext fun c => hc _ (by have := c.2; omega)
    simp only [next_reveal, pure_bind, Option.map_some, ht, keyOf, hs1, hs2]
    rfl

theorem setup_bind (A : Mat) (f : List (List Fq) × Option (Vec 5 Fq × Vec 6 Fq) → Coin.P α) :
    Eqv (setup A >>= f) (Coin.unif (Fin 5640 → Fq) >>= fun g => Coin.unif (Fin 5640 → Fq) >>= fun a =>
      f ([List.ofFn g, List.ofFn fun i => a i * (a i * a i)], keyFrom A a)) := by
  simp only [setup_eq, bind_assoc, pure_bind]
  refine (Eqv.bind_right fun a _ => ?_).trans (Eqv.comm _ _ fun a g =>
    f ([List.ofFn g, List.ofFn fun i => a i * (a i * a i)], keyFrom A a))
  exact (Eqv.unif_equiv (Equiv.subLeft (a * a)) fun g =>
    f ([List.ofFn g, List.ofFn fun i => a i * (a i * a i)], keyFrom A a)).symm

end Key

theorem keyDist : KeyDist := by
  intro A
  refine (Eqv.of_eq (bind_pure _).symm).trans ((Key.setup_bind A _).trans (Eqv.trans ?_ (Key.setup_bind A _).symm))
  refine Eqv.bind_right fun g _ => ?_
  refine (Key.redraw (K := Fin 3) (fun k x => Key.ω ^ k.val * x) (fun x => x * (x * x)) Key.tritOf
    (fun k => ((k.val : ℕ) : Fq) - 1) (fun k => mul_right_injective₀ (pow_ne_zero _ Key.ω_ne)) Key.cube_moves
    Key.trit_moves 5640 5632 fun s o => pure ([List.ofFn g, List.ofFn s], o.map (Key.keyOf A))).trans ?_
  refine Eqv.bind_right fun a _ => ?_
  simp only [Key.keyFrom]
  cases passing 5632 fun i => a i * (a i * a i) ≠ 0 with
  | none =>
    simp only [Option.map_none, Option.elim_none]
    exact Eqv.drop _ _
  | some place =>
    simp only [Option.map_some, Option.elim_some]
    exact Key.key_box A fun key => pure ([List.ofFn g, List.ofFn fun i => a i * (a i * a i)], some key)

end Gyre.Async.Arith
