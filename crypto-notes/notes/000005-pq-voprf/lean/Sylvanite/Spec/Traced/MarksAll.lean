import Sylvanite.Spec.Traced.MarksAllDefs
import Sylvanite.Spec.Traced.Marks
import Sylvanite.Spec.Traced.Verifiers
/-!
`MarkedAll s C h f d`: the context of suite `s` is built and fits `C`, and its link environment refines the code and
meets `Helpers` and `MarksAll` with the hash traces `d`.
-/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.LeakCode
open Impl Api Leak Classical Nizk Consts Suites Words
open Leak.Of.sylvanite_core hiding api.same_bytes.tr
section
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

/-- With traces `d` for the hash layer, api.rs declassifies in suite `s` what `Helpers` and `MarksAll` say: in the fault
checks, in loading any string as a key, in `public_key` of any loaded key, and in the request verifier. -/
def MarkedAll (s : params.Suite) {P : Params} (C : Consts P) {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P} (h : C.Fits) (f : ProofFits c k)
    (d : HashTr Hasher.toHashState) : Prop :=
  ∃ cx, params_ctx.Ctx.new s = .ok cx ∧ cx.s = s ∧ ∃ (wf : Ctx.WF cx C) (L : Link wf h f),
    L.env.Refines ∧ Helpers d ∧ MarksAll L.env (shows C.hashes c k) d

end

end Sylvanite.LeakCode
