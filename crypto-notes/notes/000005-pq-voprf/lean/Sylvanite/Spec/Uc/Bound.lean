import Sylvanite.Spec.Uc.Functionality
/-! Resources of an environment. -/
namespace Sylvanite.Final.Uc
open Model
variable {Q Leak : Type}

/-- Hash queries (its own and those of other protocols' parties), keys, upkeep, evaluations, direct
evaluations and checks, loads, starts and finishes. -/
structure Bound {free : Q → Prop} {R : Q → Type} {M : Model Q R} {α} (Z : Env M free Leak α)
    (qH u qU qE qV qL qS qF : ℕ) : Prop where
  hash : Z.Cost (Sum.elim (Sum.elim M.cost fun _ => 1) fun | .hash .. => 1 | _ => 0) qH
  key : Calls Z (fun | .key _ => 1 | _ => 0) u
  upkeep : Calls Z (fun | .upkeep _ => 1 | _ => 0) qU
  eval : Calls Z (fun | .eval .. => 1 | _ => 0) qE
  value : Calls Z (fun | .value .. => 1 | .check .. => 1 | _ => 0) qV
  load : Calls Z (fun | .cli q => q.wLoad | _ => 0) qL
  start : Calls Z (fun | .cli q => q.wStart | _ => 0) qS
  finish : Calls Z (fun | .cli q => q.wFinish | _ => 0) qF

end Sylvanite.Final.Uc
