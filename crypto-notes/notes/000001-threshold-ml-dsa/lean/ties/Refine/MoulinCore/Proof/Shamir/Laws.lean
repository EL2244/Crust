import Refine.MoulinCore.Proof.Shamir.Math
/-! # Dot products as weighted sums -/
noncomputable section
namespace Refine.Moulin
open Rust hiding slice_eq array_eq
open moulin_core
open Finset

theorem dotOf_eq_weighL {F : Type} {m : ℕ} [Fact m.Prime] (val : F → ZMod m) (a b : List F) :
    dotOf val a b = weighL (a.map val) (b.map val) := by
  rw [weighL_eq]; simp [dotOf]

theorem int_cast_index {m : ℕ} (s : ℕ) : ((s : ℤ) : ZMod m) = (s : ZMod m) := Int.cast_natCast s

end Refine.Moulin
