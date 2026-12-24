import NistP.Kernel.For.Small
import NistP.Small.Check.A64Whole
/-! # The writers of tables on AArch64 in the kernel -/
namespace NistP.Kernel.Small
open Isa.Kernel
open NistP.Small NistP.SmallBase.Trace Isa

open Small.A64 in
@[kernel_rule] theorem writerA64_rule {U d D i hs l c} (a : (hs.length == (D.pieces i).length) = true) (s : ((D.pieces i).zip hs).map (fun x => (x.2, x.1.2.map inState)) = l)
    (k : carry U D = c) (b : flowCheck U.le rawBase state.length writerGiven c (stepsOf d.means l) noNeed (Expect.writer · D.consts i) = true)
    (f : flowCheck U.le rawBase state.length writerGiven c (stepsOf d.means (l.take 1)) noNeed Expect.onCurve = true) : writerOk U d D i hs = true := by
  subst k s
  have : writerSteps d D i hs = stepsOf d.means (((D.pieces i).zip hs).map fun x => (x.2, x.1.2.map inState)) := by simp [writerSteps, stepsOf]
  simp only [writerOk, a, this, take_steps, b, f, Bool.and_self]

end NistP.Kernel.Small
