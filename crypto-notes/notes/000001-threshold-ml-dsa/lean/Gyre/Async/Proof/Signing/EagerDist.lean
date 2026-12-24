import Gyre.Async.Proof.Arith.Base1
import Gyre.Async.Proof.Arith.Plan
import Gyre.Async.Proof.Count.Map
import Gyre.Async.Proof.Model.BasicStep
/-! # Programs under fixed hash answers, and draws made ahead of time

This module evaluates programs whose hash queries are answered by a fixed, state-passing handler rather than by fresh
random draws. It also treats random draws that are made ahead of time, before the program asks for them. Both views
serve to compare the distribution of a program's outcome with its distribution under other ways of answering the hash. -/
open Gyre.Async.Arith Gyre.Async.Count Common Common.Coin
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Classical
open Common (mean ind)
open scoped ENNReal
variable {α β σ Qu : Type} {Re : Qu → Type}

/-- The value of a program run against the plain handler `h`, paid by `g` on its result and last state. A return pays `g a
s`. A coin with bound `n` averages over a uniform draw from `Fin (n + 1)`. An ask of `x` continues with the answer and
the new state given by `h x s`. -/
def worth (h : (x : Qu) → σ → Re x × σ) (g : α → σ → ℝ≥0∞) : Coin.Prog Qu Re α → σ → ℝ≥0∞
  | .ret a, s => g a s
  | .coin n k, s => mean (Common.unif (Fin (n + 1))) fun i => worth h g (k i) s
  | .ask x k, s => worth h g (k (h x s).1) (h x s).2

namespace Eager
def valOn (H : Bytes → Common.Out) (g : α → ℝ≥0∞) : Coin.P α → ℝ≥0∞
  | .ret a => g a
  | .coin n k => mean (Common.unif (Fin (n + 1))) fun i => valOn H g (k i)
  | .ask x k => valOn H g (k (H x))
variable {H : Bytes → Common.Out}

theorem valOn_bind (g : β → ℝ≥0∞) (p : Coin.P α) (f : α → Coin.P β) :
    valOn H g (p >>= f) = valOn H (fun a => valOn H g (f a)) p := by
  induction p with
  | ret a => rfl
  | coin n k ih => simp only [coin_bind, valOn, ih]
  | ask x k ih => simp only [ask_bind, valOn, ih]

theorem valOn_congr {g g' : α → ℝ≥0∞} {p : Coin.P α} (h : ∀ a, Arith.Leaf p a → g a = g' a) : valOn H g p = valOn H g' p := by
  induction p with
  | ret a => exact h a (.ret a)
  | coin n k ih => exact congrArg _ (funext fun i => ih i fun a ha => h a (.coin i ha))
  | ask x k ih => exact ih _ fun a ha => h a (.ask _ ha)

theorem valOn_unif [Fintype β] [Nonempty β] (g : α → ℝ≥0∞) (f : β → Coin.P α) :
    valOn H g (Coin.unif β >>= f) = mean (Common.unif β) fun b => valOn H g (f b) :=
  mean_unif_congr (Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm).symm
    fun b => valOn H g (f b)

theorem mean_update {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X] (i : ι) (g : (ι → X) → ℝ≥0∞) :
    mean (Common.unif (ι → X)) g =
      mean (Common.unif X) fun a => mean (Common.unif (ι → X)) fun ω => g (Function.update ω i a) := by
  have e := unif_eq_prodDist (ι := ι) (X := fun _ => X)
  have := mean_prodDist_update (X := fun _ : ι => X) (fun _ => Common.unif X) i g
  rw [← e] at this
  exact this

theorem prob_eq (p : Coin.P Bool) (T : Table) : prob p T = mean (Coin.law p T) fun b => ind (b = true) := by
  unfold prob mean ind
  rw [tsum_eq_single true fun b hb => by simp [hb]]
  simp

theorem leaf_finite (p : Coin.P α) : {a | Arith.Leaf p a}.Finite := by
  induction p with
  | ret a => exact (Set.finite_singleton a).subset fun b hb => leaf_pure.1 hb
  | coin n k ih => exact (Set.finite_iUnion ih).subset fun b hb => Set.mem_iUnion.2 (Base.leaf_coin.1 hb)
  | ask x k ih => exact (Set.finite_iUnion ih).subset fun b hb => Set.mem_iUnion.2 (Base.leaf_ask.1 hb)

theorem exists_leaf (p : Coin.P α) : ∃ a, Arith.Leaf p a := by
  induction p with
  | ret a => exact ⟨a, .ret a⟩
  | coin n k ih => exact (ih 0).imp fun a h => .coin 0 h
  | ask x k ih => exact (ih 0).imp fun a h => .ask 0 h

end Eager
end Gyre.Async.Base
