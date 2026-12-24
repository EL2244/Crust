import Aggregate.Kernel.Proof.TablesDefs
/-! # The data for tables 8 to 13

Tables 8, 9 and 13 of the stack (section 6 of specs/aggregate-proof-system.md) are the same in all lists that one set of data serves, and tables 10 to 12 go by
the size of the inner proof. -/

namespace Aggregate.Iop.Fidelity.Kernel

structure StackNums where (mc lmc cells lm top11 top12 lens : Nat)

structure StackData where
  (tpls rows vals exprs : NT)
  count : Nat
  (s8 s9 s13 : TT)
  (s10 s11 s12 : Nat → TT)
  nums : Nat → StackNums

variable (S : StackData)

def StackData.dat (t : TT) : Dat := codeDat S.tpls S.rows S.vals t

def StackData.codes (n : Nat) : List Dat := [S.s8, S.s9, S.s10 n, S.s11 n, S.s12 n, S.s13].map S.dat

end Aggregate.Iop.Fidelity.Kernel
