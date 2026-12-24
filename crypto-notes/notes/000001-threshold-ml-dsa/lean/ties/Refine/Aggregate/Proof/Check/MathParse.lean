import Aggregate.Outer.Proof.Reader.RefPure
import Refine.Aggregate.Proof.Check.MathOpen
open Aggregate.Reader

open Classical Finset Aggregate.Iop Aggregate.Iop.Entries Aggregate.Iop.KeyLists Aggregate.Iop.CompileOuter Aggregate.Iop.Compile

namespace Refine.Aggregate.Math.Check

theorem range_at {com : Words Nw} {a m : ℕ} (h : a + m ≤ com.1.length) :
    (List.range m).map (fun i => com.at (a + i)) = (com.1.drop a).take m := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 _
  have : a + i < com.1.length := by simp at h1; omega
  simp [Words.at, List.getD_eq_getElem?_getD, this]

theorem pt_take {m : ℕ} (w : List Word) : ∀ i < m, pt (w.take m) i = pt w i := by
  intro i hi
  simp [pt, List.getD_eq_getElem?_getD, hi]

end Refine.Aggregate.Math.Check
