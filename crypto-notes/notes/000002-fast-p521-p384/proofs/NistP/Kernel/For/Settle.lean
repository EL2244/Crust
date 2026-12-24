import NistP.Kernel.For.Returns
import NistP.Kernel.For.Flow
import NistP.Small.Check.Settle
/-! # Rules for Small/Check/Settle -/
namespace NistP.Kernel.Small
open Isa.Kernel
open Isa NistP.Small NistP.Small.X86

@[kernel_rule] theorem settledWriter_rule {p F le d D x l c t} (_ : Hint (settledFns p F d (D.paced (x.1.headD 0)) x.2) l)
    (a : (x.2 < 4 && x.1 ≠ [] && (D.pieces x.2).all fun y => ((plainFns l).lookup y.1).isSome) = true)
    (w : (l.all fun y => (F.tried x.1).all fun v => leavesOk p d (call p F (writerRun (D.paced v) y.1)) y.2) = true)
    (k : carry F D = c) (s : (D.pieces x.2).map (fun y => (((plainFns l).lookup y.1).getD default, y.2.map (inState D))) = t)
    (b : flowCheck le rawBase (state D).length writerGiven c (stepsOf d.means t) noNeed (Expect.writer · D.consts x.2) = true)
    (o : flowCheck le rawBase (state D).length writerGiven c (stepsOf d.means (t.take 1)) noNeed Expect.onCurve = true) : settledWriterOk p F le d D x = true := by
  subst k s
  unfold settledWriterOk
  refine foundOk_of (a := l) ?_
  rw [← take_steps] at o
  simp only [stepsOf, List.map_map, Function.comp_def] at b o
  simp only [a, w, writerSteps, b, o, Bool.and_self]

end NistP.Kernel.Small
