import Refine.Aggregate.Proof.Abs
open Refine.Aggregate

namespace Aggregate.Reader
open Aeneas Aeneas.Std Result Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter

@[simp] theorem _root_.Refine.Aggregate.wd_unwd (w : Word) : wd (unwd w) = w := rfl
@[simp] theorem _root_.Refine.Aggregate.unwd_wd (x : U64) : unwd (wd x) = x := rfl

theorem _root_.Refine.Aggregate.fn_arr (n : Usize) (k : ℕ) (hk : k ≤ n.val) (h94 : k ≤ 110) (u : Val) :
    (fn (arr n u) : Fin k → Word) = fun j => u (Fin.castLE h94 j) := by
  funext j
  have h1 : j.val < n.val := lt_of_lt_of_le j.isLt hk
  have h2 : j.val < 110 := lt_of_lt_of_le j.isLt h94
  simp [fn, arr, h1, h2, Fin.castLE]

end Aggregate.Reader
