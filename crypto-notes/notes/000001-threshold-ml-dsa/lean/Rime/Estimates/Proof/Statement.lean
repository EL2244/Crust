import Rime.Estimates.Proof.Statement.Terms
/-! # Suites 7 and 11: the range of the claims, and the attempts asked of the ideal box -/
noncomputable section
namespace Rime.Estimates.Bound
open Classical Finset Shared.Games Common
/-- A claim at each row, world, set C' of T - 1 parties with its dealer ld, and allowed choice x. -/
def EachFlags (P : ∀ (ρ : Row) (W : World ρ.n), PieceSet (Masked.setting ρ W) → Fin ρ.n → Choice → Prop) : Prop :=
  ∀ ρ ∈ rows, ∀ W C' ld x, Fit C' ld → x.Ok → P ρ W C' ld x
/-- A call that asks the ideal box for an attempt that fails ok. -/
def Odd {t : ℕ} (ok : Rest.Core.Try t → Prop) : Rest.Core.Call t ⊕ Empty → Bool
  | .inl (.draw a) => !decide (ok a)
  | _ => false
/-- Each attempt that the layer asks of the ideal box has at most min(T, N - f) honest signers, for f corrupt parties, the
row's L and the row's M. -/
def Names : Prop := ∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) x s,
  Law.Calls (Odd fun a => a.h ≤ min ρ.t (ρ.n - #W.C) ∧ a.D = ρ.L ∧ a.M = Rest.Core.rowM ρ) ((Rest.Core.Many.toIdeal C').host x s) 0
end Rime.Estimates.Bound
