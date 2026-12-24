import Gyre.Async.Proof.Signing.Run
open Gyre.Async.Arith Common Common.Coin
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith
variable {Qu Qu' σ β γ : Type} {Re : Qu → Type}

theorem plain_bind {p : Coin.Prog Qu Re β} {f : β → Coin.Prog Qu Re γ} (hp : Plain p) (hf : ∀ b, Plain (f b)) :
    Plain (p.bind f) := by
  induction p with
  | ret b => exact hf b
  | coin n k ih => exact hp.elim
  | ask x k ih => exact fun r => ih r (hp r)

theorem eval_call (x : Qu) : Plain (Coin.call x : Coin.Prog Qu Re (Re x)) := fun _ => trivial

theorem evalQ_bind (h : (x : Qu) → σ → Re x × σ) {p : Coin.Prog Qu Re β} (hp : Plain p) (f : β → Coin.Prog Qu Re γ) (d : γ)
    (d' : β) (s : σ) : evalQ h d (p.bind f) s = evalQ h d (f (evalQ h d' p s).1) (evalQ h d' p s).2 := by
  induction p generalizing s with
  | ret b => rfl
  | coin n k ih => exact hp.elim
  | ask x k ih => exact ih _ (hp _) _

theorem evalQ_ret (h : (x : Qu) → σ → Re x × σ) (d b : β) (s : σ) : evalQ h d (Coin.Prog.ret b) s = (b, s) := rfl

theorem evalQ_call (h : (x : Qu) → σ → Re x × σ) (x : Qu) (d : Re x) (s : σ) :
    evalQ h d (Coin.call x : Coin.Prog Qu Re (Re x)) s = h x s := rfl

variable {L : Type} [Field L] [Algebra Fq L]

theorem bind_eq (p : Coin.Prog Qu Re β) (f : β → Coin.Prog Qu Re γ) : (p >>= f) = p.bind f := rfl

theorem stepsOn_length {α : Type} (H : Bytes → Common.Out) (sup : ℕ → Fq) :
    ∀ n (g : Arith.Circ Fq α × ℕ), (stepsOn H sup n g).1.length = n
  | 0, _ => rfl
  | n + 1, _ => congrArg (· + 1) (stepsOn_length H sup n _)

attribute [local irreducible] stepsOn

variable (H : Bytes → Common.Out) (t : ℕ → ℕ → Fq) (k : Key)

variable {H t k}

omit [Field L] [Algebra Fq L] in
theorem stepsOn_succ {α : Type} (sup : ℕ → Fq) (n : ℕ) (g : Arith.Circ Fq α × ℕ) : (stepsOn H sup (n + 1) g).1 =
    (nextOn H sup g.1 g.2).1 :: (stepsOn H sup n (nextOn H sup g.1 g.2).2).1 := by
  rw [stepsOn]

end Gyre.Async.Base
