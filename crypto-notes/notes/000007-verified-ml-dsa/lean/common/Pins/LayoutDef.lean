import Processor.Stmt
/-! What a call may find in the places that hold none of its arguments. -/
namespace MlDsa.Processor

/-- s' is s but for the flags, the registers that neither hold an argument or the return address nor are given back, the workspace, the
stack below sp and all memory outside the ranges of c. -/
def Call.Same (c : Call) (s s' : State) : Prop :=
  s'.rip = s.rip ∧ (∀ r ∈ c.T.held ++ c.T.link.toList ++ c.T.args, s'.reg r = s.reg r) ∧
  ∀ a, inside ((c.top, c.over) :: c.rights.read) a 1 → s'.mem (.ofNat 64 a) = s.mem (.ofNat 64 a)
end MlDsa.Processor
