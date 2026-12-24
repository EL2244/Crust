import Model.Skel.First
import Model.Base
/-! Sampling without replacement. -/
namespace Threshold.Target
open Skel Classical
/-- Each listed point in turn gets a uniform value among those not yet taken. -/
noncomputable def inj {T V : Type} (v₀ : V) : List T → List V → Dist (T → V)
  | [], _ => .pure fun _ => v₀
  | x :: l, u => (Dist.unif u).bind fun v => (inj v₀ l (u.erase v)).map (setAt · x v)
/-- The inverse, by a search. -/
noncomputable def seek {K V : Type} [MM.FinT K] (ι : K → V) (v : V) : Option K := (MM.univ K).find? (ι · = v)
end Threshold.Target
