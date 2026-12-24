import NistP.Small.Sums
import NistP.Kernel.Written
/-! # Controls of the comparison up to the order of sums -/
namespace NistP.Small.Sums
open Isa

/-- x0 + lo(x1, x2) + hi(x1, x2) + lo(x2, x3), added in the order given, then shifted -/
def summed (order : List Nat) (o := Op.add) (last := Op.mul52lo) : Fn :=
  ⟨4, [.op .mul52lo (.n 1) (.n 2) (.c 0), .op .mul52hi (.n 1) (.n 2) (.c 0), .op last (.n 2) (.n 3) (.c 0)] ++
    order.zipIdx.map (fun e => .op (if e.2 = 1 then o else .add) (.n (if e.2 = 0 then 0 else 6 + e.2)) (.n e.1) (.c 0)) ++ [.op .sar (.n (6 + order.length)) (.c 52) (.c 0)], [.n (7 + order.length)]⟩

/-- another order is taken; a term left out, a term twice, a difference and another product are refused. -/
#control orders : (!Word.sameFn .nil 0 (summed [4, 5, 6]) (summed [6, 4, 5]) && [summed [6, 4, 5], summed [4, 5], summed [4, 5, 5], summed [6, 4, 5, 5], summed [6, 4, 5] .sub,
    summed [6, 4, 5] .add .mul52hi].map (alike .nil 0 (summed [4, 5, 6])) == [true, false, false, false, false, false]) = true

end NistP.Small.Sums
