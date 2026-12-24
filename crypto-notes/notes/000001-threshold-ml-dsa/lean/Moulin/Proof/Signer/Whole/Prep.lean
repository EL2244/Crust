import Moulin.Model.Functions
/-! # Helpers for programs on an arithmetic black box

This module defines four helpers for programs on shared values modulo `P`: `most`, the largest number of parties of a
parameter set; `nth`, an entry of a vector or 0 past its end; `sqrtLow`, the square root below P / 2; and `turned`,
which gives the slots of the conjugate. -/
open Common
noncomputable section
namespace Moulin.Proof.Up
open Classical Finset Function Shared.Games

/-- The largest number of parties of a parameter set. -/
def most : Class → ℕ | .c32 => 32 | .c128 => 128
variable {S S' ι κ α β : Type} {n g : ℕ}

/-- Entry `i` of a vector, or 0 past its end. -/
def nth [Zero α] (v : Fin n → α) (i : ℕ) : α := if h : i < n then v ⟨i, h⟩ else 0

variable [AddCommGroup S] [Module Fp S] [One S] [Fintype ι] [Fintype κ]
/-- The square root below P / 2. -/
def _root_.Moulin.Proof.sqrtLow (a : Fp) : Fp := epsilon fun s => 2 * s.val < Moulin.P ∧ s * s = a

/-- Slot `255 - k` at place `k`, which gives the slots of the conjugate. -/
def turned (v : Vec n S) : Vec n S := fun c => v (finProdFinEquiv (c.divNat, c.modNat.rev))

end Moulin.Proof.Up
