import Gyre.Async.Proof.Signing.Run
import Gyre.Async.Statement.Game.Fallback
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Fallback.Cover
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Classical Filter
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]

def heads (σ : State ℕ (V L)) : List (Header ℕ (V L)) :=
  σ.procs.flatMap fun x => x.mem.filterMap fun | .dealt _ _ H => some H | _ => none
theorem mem_heads {σ : State ℕ (V L)} {x} (hx : x ∈ σ.procs) {s ks H} (h : .dealt s ks H ∈ x.mem) : H ∈ heads σ :=
  List.mem_flatMap.2 ⟨x, hx, List.mem_filterMap.2 ⟨_, h, rfl⟩⟩
def aimS : Option (Call₂ (V L)) → List (Place (V L))
  | some (.old x) => x.aim.toList.map fun w => Place.offset w.1 w.2.1 w.2.2.1 w.2.2.2
  | _ => []
def aimR : Option (Call₂ (V L)) → List (SaltName (V L)) | some (.salt x _) => [x] | _ => []

end Gyre.Async.Fallback.Cover
