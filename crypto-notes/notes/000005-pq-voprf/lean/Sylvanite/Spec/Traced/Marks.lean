import Sylvanite.TCB.Traces.Marks
/-! In each suite, each call of api.rs returns and declassifies the words of Spec/Leak. -/
open Aeneas Aeneas.Std sylvanite_core
set_option maxRecDepth 100000
namespace Sylvanite.LeakCode
open Impl Api Leak Classical Nizk Consts Suites
open Leak.Of.sylvanite_core hiding api.same_bytes.tr

section
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

/-- With traces `d` for the hash layer, api.rs declassifies in suite `s` what Spec/Leak says. -/
def Marked (s : params.Suite) {P : Params} (C : Consts P) {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P} (h : C.Fits) (f : ProofFits c k)
    (d : HashTr Hasher.toHashState) : Prop :=
  ∃ cx, params_ctx.Ctx.new s = .ok cx ∧ cx.s = s ∧ ∃ (wf : Ctx.WF cx C) (L : Link wf h f),
    L.env.Refines ∧ Silent d ∧ Marks L.env (shows C.hashes c k) d

end

end Sylvanite.LeakCode
