import Sylvanite.Spec.Leak.Trace
/-! The depth of the call stack along a trace. -/
namespace Sylvanite.Leak

/-- The largest number of open calls, starting with `n`. -/
def depthFrom (n : ℕ) : Trace → ℕ
  | [] => n
  | .call :: t => max n (depthFrom (n + 1) t)
  | .ret :: t => max n (depthFrom (n - 1) t)
  | _ :: t => depthFrom n t

def depth (t : Trace) : ℕ := depthFrom 0 t

end Sylvanite.Leak
