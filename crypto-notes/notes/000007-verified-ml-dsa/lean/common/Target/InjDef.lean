import Prob.First
import Basic.Finite
/-! Sampling without replacement. -/
namespace MlDsa.Target
open Skel Classical
/-- Each listed point in turn gets a uniform value among those not yet taken. -/
noncomputable def inj {T V : Type} (v₀ : V) : List T → List V → Dist (T → V)
  | [], _ => .pure fun _ => v₀
  | x :: l, u => (Dist.unif u).bind fun v => (inj v₀ l (u.erase v)).map (setAt · x v)
end MlDsa.Target
