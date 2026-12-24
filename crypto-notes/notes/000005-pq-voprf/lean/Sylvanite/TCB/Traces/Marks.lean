import Meta.Decl
import Meta.Quiet
import Sylvanite.Spec.Traced.MarksDefs
import Sylvanite.Spec.Traced.Code.KeysDraw
import Sylvanite.Spec.Lemmas.Math.Leak.Results
import Sylvanite.Spec.Code.Api
import Sylvanite.Spec.Leak.Ideal
import Sylvanite.Spec.Code.HashInst
/-!
Call depth and declassified values of further entry points of api.rs. SHAKE256 and the ideal oracle declassify
nothing (`Quiet`).
-/
open Aeneas Aeneas.Std sylvanite_core
set_option maxRecDepth 100000
declass 8 api.Server.key_ref api.Server.erase api.Evaluator.erase api.same_bytes api.Evaluator.key_ref api.Server.skip_fault_check

namespace Sylvanite.LeakCode
open Impl Api Leak Classical Nizk Consts Suites
open Leak.Of.sylvanite_core hiding api.same_bytes.tr

quiet_theorem quiet_shake : Quiet (s := (@Hasher.sponge_rs Perm.keccak_rs).toHashState) Of.shake.tr

theorem good_ops (k : ℕ) : Good true 8 (Prim.ops k) := (Good.ops k).mono rfl rfl
theorem good_asks (a b : ℕ) : Good true 8 (asks a b) := (good_ops _).append (Good.cons _ rfl (good_ops _))

theorem quiet_ideal (O) : Quiet (s := (Hasher.oracle O).toHashState) idealTr :=
  ⟨Good.cons _ rfl Good.nil', fun _ _ => good_ops _, fun _ _ => good_ops _, fun _ => good_asks .., fun _ => good_asks ..,
    fun _ _ => good_ops _, fun _ _ _ => good_asks .., fun _ _ => Good.flatMap _ fun _ => good_asks ..,
    fun _ _ _ _ => Good.flatMap _ fun _ => good_asks .., trivial⟩

end Sylvanite.LeakCode
