import Sylvanite.Spec.Uc.Functionality
/-! The oracle queries and purchases of the simulators. Their own tables and
databases are not counted. -/
namespace Sylvanite.Final.Uc

/-- For a POPRF simulator that spends `a` on a hash query and `c` on a call, `n` outputs, and the hash
queries of a load, Blind, the answer to a repeated request (`Kit.again`) and Finalize. -/
def Wrap.callCost (a c n cLoad cBlind cEval cFin : ℕ) : SimQ → ℕ
  | .accept .. => cEval * a + c
  | .respond .. => c + cFin * a + n * (2 * c + 1)
  | .load _ => cLoad * a
  | .start .. => cBlind * a
  | .finish .. => cFin * a + n * (2 * c + 1) + n * c
  | _ => c

/-- The same when clients load any key. -/
def mixedCost : SimQ → ℕ
  | .key _ => 0
  | .start .. => 2 ^ 47
  | .load _ | .accept .. => 2 ^ 39
  | _ => 2 ^ 22

end Sylvanite.Final.Uc
