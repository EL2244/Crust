import Mathlib
import Common.Basic
open Common
noncomputable section
namespace Shared.Circuit
open Classical Finset

variable {Q Q' α β σ S : Type} {n : ℕ} [AddCommGroup S] [Module Fq S] [One S]

/-- Entry `i` of a vector, or 0 past its end. -/
def _root_.Moulin.Engine.nth [Zero α] (v : Fin n → α) (i : ℕ) : α := if h : i < n then v ⟨i, h⟩ else 0

end Shared.Circuit
