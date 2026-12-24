import Processor.Stmt
/-! What a call leaves behind. -/
namespace MlDsa.Processor

/-- The registers that a call gives back and the return address as at the call, the flags of a comparison of zeros, and zero in all other
registers that show, in the stack and in the workspace. -/
def Call.clean (c : Call) : List Nat :=
  (c.T.seen.map fun r => if r = c.T.sp then c.top + c.over else if r ∈ c.T.held ++ c.T.link.toList then (c.P.regs r).toNat
    else if r ∈ c.T.equal then 1 else 0) ++ .replicate (c.I.stack + c.work) 0

end MlDsa.Processor
