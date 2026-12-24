import Sylvanite.Spec.Traced.Final.Dict
import Sylvanite.Spec.Lemmas.Math.Final.LazyCosts
/-! The traces of the verifiers, computed from public bytes by programs that hash few and short strings. -/
open Aeneas Aeneas.Std Result sylvanite_core

namespace Sylvanite.Leak
open Cost Final Impl Leak.Seq Hash

/-- As `asking`, but a string of `2 ^ 24` bytes or more reads as zero. -/
def askShort {α : Type} (f : Code α) (n : ℕ) : Asking (Option α) :=
  (asking f n).subst fun b => if b.length < 2 ^ 24 then Comp.ask b else .pure 0

/-- The result with the trace `u`. -/
def showing {α : Type} (m : Result α) (u : Trace) : Result (α × Trace) := m >>= fun a => ok (a, u)

variable [δ : Dict]
open Of.sylvanite_core

section
variable (id : U8) (b : Slice U8) (r : Array U8 num(digestBytes + 1)#usize) (n : ℕ)

noncomputable def seeAny := askShort (code (fun O => showing (@api.PublicKey.validate_any (Hasher.oracle O) id b)
  (@api.PublicKey.validate_any.tr (Hasher.oracle O) δ.d id b)) (anyTr id b)) n
noncomputable def seeFull := askShort (code (fun O => showing (@api.PublicKey.validate (Hasher.oracle O) id b r)
  (@api.PublicKey.validate.tr (Hasher.oracle O) δ.d id b r)) (fullTr id b r)) n
noncomputable def seeShort := askShort (code (fun O => showing (@api.PublicKey.from_short (Hasher.oracle O) id b r)
  (@api.PublicKey.from_short.tr (Hasher.oracle O) δ.d id b r)) (shortTr id b r)) n

end

section
variable (cx : params_ctx.Ctx) (pk info req : Slice U8) (n : ℕ) (O : Bytes → Block)

noncomputable def byKey : core.result.Result keygen.Key params_ctx.Error → Result (Verdict × Trace)
  | .Ok key => showing (@server.verify_request (Hasher.oracle O) cx key info req)
      (@server.verify_request.tr (Hasher.oracle O) δ.d cx key info req)
  | .Err _ => ok (none, [])

noncomputable def byShort : core.result.Result (alloc.vec.Vec U8) params_ctx.Error → Result (Verdict × Trace)
  | .Ok s => @keygen.load_short (Hasher.oracle O) cx s.deref >>= byKey cx info req O
  | .Err _ => ok (none, [])

/-- Shortens and loads the public key, and verifies the request. -/
noncomputable def seeRequest := askShort (code
  (fun O => @keygen.shorten (Hasher.oracle O) cx pk >>= byShort cx info req O) (requestTr cx pk info req)) n

end

end Sylvanite.Leak
