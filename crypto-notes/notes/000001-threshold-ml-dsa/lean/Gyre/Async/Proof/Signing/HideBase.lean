import Gyre.Async.Proof.Arith.AheadRun
import Gyre.Async.Proof.Model.BasicStep
import Common.Regularity.Proof.Ring
noncomputable section
namespace Gyre.Async.Base.Hide
open Gyre.Async.Arith Classical
variable {Q Q' α β σ : Type} {R : Q → Type}

theorem calls_none (c : Q → Bool) (hc : ∀ x, c x = false) : ∀ (p : Common.Coin.Prog Q R α) (m : ℕ), p.Calls c m := by
  intro p
  induction p with
  | ret _ => intro m; trivial
  | coin n k ih => intro m i; exact ih i m
  | ask x k ih => intro m; exact ⟨by simp [hc x], fun r => ih r _⟩

end Gyre.Async.Base.Hide
