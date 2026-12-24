import Sylvanite.TCB.Traces.Hidden
import Sylvanite.TCB.Traces.Seq
import Sylvanite.Spec.Leak.Ideal
import Sylvanite.Spec.Math.Cost.Tree
import Sylvanite.Spec.Code.ProtoMain
import Sylvanite.Spec.Code.ProtoKeys
/-! The traces of the verifiers, computed from public bytes by programs with few hash calls. -/
open Aeneas Aeneas.Std Result sylvanite_core

namespace Sylvanite.Leak
open Cost Final Impl Leak.Seq Hash

abbrev Asking := Comp Bytes fun _ => Block

/-- The code as a program that makes at most `n` hash calls. -/
def asking {α : Type} (f : Code α) (n : ℕ) : Asking (Option α) :=
  (f.tree n []).subst fun
    | .inl _ => .pure ()
    | .inr b => Comp.ask b

/-- The result with the hidden trace. -/
def traced {α : Type} (m : Result α) (t : Trace) : Result (α × Trace) := m >>= fun a => ok (a, hide t)

/-! ### Loading a key -/

section
variable (id : U8) (b : Slice U8) (r : Array U8 num(digestBytes + 1)#usize)
noncomputable def anyTr (O) := @Of.sylvanite_core.api.PublicKey.validate_any.tr (Hasher.oracle O) oracleTr id b
noncomputable def fullTr (O) := @Of.sylvanite_core.api.PublicKey.validate.tr (Hasher.oracle O) oracleTr id b r
noncomputable def shortTr (O) := @Of.sylvanite_core.api.PublicKey.from_short.tr (Hasher.oracle O) oracleTr id b r

end

/-! ### Verifying a request under the key that the public key defines -/

section
variable (cx : params_ctx.Ctx) (pk info req : Slice U8) (O : Bytes → Block)
abbrev Verdict := Option (alloc.vec.Vec U64 × alloc.vec.Vec U64)

noncomputable def verifyTr (key : keygen.Key) :=
  @Of.sylvanite_core.server.verify_request.tr (Hasher.oracle O) oracleTr cx key info req

noncomputable def underKey : core.result.Result keygen.Key params_ctx.Error → Result (Verdict × Trace)
  | .Ok key => traced (@server.verify_request (Hasher.oracle O) cx key info req) (verifyTr cx info req O key)
  | .Err _ => ok (none, [])
noncomputable def underKeyTr : core.result.Result keygen.Key params_ctx.Error → Trace
  | .Ok key => verifyTr cx info req O key
  | .Err _ => []

noncomputable def underShort : core.result.Result (alloc.vec.Vec U8) params_ctx.Error → Result (Verdict × Trace)
  | .Ok s => @keygen.load_short (Hasher.oracle O) cx s.deref >>= underKey cx info req O
  | .Err _ => ok (none, [])
noncomputable def underShortTr : core.result.Result (alloc.vec.Vec U8) params_ctx.Error → Trace
  | .Ok s => Tr.seq (@Of.sylvanite_core.keygen.load_short.tr (Hasher.oracle O) oracleTr cx s.deref)
      (@keygen.load_short (Hasher.oracle O) cx s.deref) (underKeyTr cx info req O)
  | .Err _ => []

noncomputable def requestTr := Tr.seq (@Of.sylvanite_core.keygen.shorten.tr (Hasher.oracle O) oracleTr cx pk)
  (@keygen.shorten (Hasher.oracle O) cx pk) (underShortTr cx info req O)

end

end Sylvanite.Leak
