import Gyre.Async.Proof.Arith.Base
open Common

noncomputable section
namespace Gyre.Async.Arith.Prepare
open Classical Finset

variable {slot : ℕ → ℕ}

attribute [local irreducible] Coin.unif passing

theorem const_eq (m : ℤ) : (const m : Fq) = m := by simp [const]

theorem slot_lt {n m : ℕ} {p : Fin n → Prop} (h : passing m p = some slot) : ∀ c < m, slot c < n :=
  fun c hc => ((passing_spec h).1 c hc).1

end Gyre.Async.Arith.Prepare
