import Sylvanite.Proof.Leak.Final.Keys
import Sylvanite.Proof.Leak.Final.Serve
import Sylvanite.Proof.Leak.Final.Client
/-! The API and its traces match the specification with its leakage completed. -/
open Aeneas Aeneas.Std sylvanite_core
namespace Sylvanite.Impl.Code
open Final Bridge Leak
variable [δ : Dict]

noncomputable def api_matches {O : Bytes → Block} : letI := Hashing.oracle O
    ∀ {E : Env} {β n L c} (K : Known E β n L c) (Good) (twice : Bool)
      (dp : ∀ st K w m r, (E.N.proveCl st K w m r).Det) (dv : ∀ st A π, (E.N.pk.verify st A π).Det),
    (apiCalls E.cx.s.id twice).Matches (apiTraces O E.cx.s.id twice) (specL E β L Good)
      (complete E.cx E.P n.minReq n.maxReq c twice) O (bodyL E β L) := by
  letI := Hashing.oracle O
  intro E β n L c K Good twice dp dv
  exact {
    sk := SkT E, ck := CkT E, st := StT E
    seed := match_seed K Good twice dp dv
    derive := match_derive K Good twice dp dv
    names := match_names K Good twice dp dv
    cref := match_cref K Good twice dp dv
    shorten := match_shorten K Good twice dp dv
    generate := match_generate K Good twice dp dv
    upkeep := match_upkeep K Good twice dp dv
    blindEval := match_blindEval K Good twice dp dv
    longEval := match_longEval K Good twice dp dv
    evaluate := match_evaluate K Good twice dp dv
    verify := match_verify K Good twice dp dv
    validate := match_validate K Good twice dp dv
    stored := match_stored K Good twice dp dv
    longValue := match_longValue K Good twice dp dv
    longCheck := match_longCheck K Good twice dp dv
    longKey := match_longKey K Good twice dp dv
    longShort := match_longShort K Good twice dp dv
    blindLaw := match_blindLaw K Good twice dp dv
    blind := match_blind K Good twice dp dv
    finalize := match_finalize K Good twice dp dv
    longBlind := match_longBlind K Good twice dp dv
    longFinal := match_longFinal K Good twice dp dv }

end Sylvanite.Impl.Code
