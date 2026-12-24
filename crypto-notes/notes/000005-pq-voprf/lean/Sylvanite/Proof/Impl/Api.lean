import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Spec.Code.Api
import Sylvanite.Proof.Impl.ApiEnd
import Sylvanite.Proof.Impl.ApiServer
import Sylvanite.Proof.Impl.ApiVerify
import Sylvanite.Proof.Impl.ApiLen
/-! The verdict on code/core/src/api.rs. The statements are in Spec/Code/ApiDefs.lean. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Api
open Suites Nizk Consts

theorem api_of {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
    {c : ClientCfg P K} {k : KeyCfg P} {h : C.Fits} {f : ProofFits c k} {s n}
    (v : Verified s C h f) {lam a w β : ℕ} (hc : c.Ok) (hk : k.Ok lam a) (hN : P.NoWrap)
    (hB : (C.full c k).Bounded w β)
    (l : ∀ {cx}, params_ctx.Ctx.new s = .ok cx → cx.s = s ∧ Lengths cx n ∧ Shape cx n) :
    Refines s n ∧ ApiCorrect s.id ∧ Total s.id := by
  obtain ⟨cx, e, cor, np, wf, L, R, -⟩ := v
  obtain ⟨rfl, ln, sh⟩ := l e
  have Y : Ready cx := ⟨sh.suite, e, np, R.errors⟩
  have cl := client_of wf Y ln
  have p : Parts L.env n := ⟨Y, R, cor, ln, sh, cl, server_of R (L.good hc hk hN hB) Y ln cl,
    evaluator_load_eq Y, fun _ => make_ref_spec _ _, evaluate_spec, verify_of R⟩
  exact ⟨⟨cx, e, rfl, ln, sh, cl, p.server, p.evaluator⟩, p.isCorrect, p.total⟩

protected theorem _root_.Sylvanite.SuiteId.api_all (s : SuiteId) : Refines s.rust (sizesN s.rust) ∧ ApiCorrect s.rust.id ∧
    Total s.rust.id :=
  api_of s.verified s.clOk s.keyOk s.noWrap s.bounded s.lengths

protected theorem _root_.Sylvanite.SuiteId.api (s : SuiteId) : Refines s.rust (sizesN s.rust) := s.api_all.1
protected theorem _root_.Sylvanite.SuiteId.api_correct (s : SuiteId) : ApiCorrect s.rust.id := s.api_all.2.1
protected theorem _root_.Sylvanite.SuiteId.api_noPanic (s : SuiteId) : Total s.rust.id := s.api_all.2.2

/-- **The API**, for every hash function, with no hypotheses. -/
theorem api_verified : Common ∧
    Verdict suites.P192T size_P192T ∧
    Verdict suites.V192 size_V192 ∧
    Verdict suites.V192T size_V192T ∧
    Verdict suites.B192 size_B192 :=
  ⟨api_common,
    ⟨SuiteId.P192T.api, covers_P192T, SuiteId.P192T.api_correct, SuiteId.P192T.api_noPanic⟩,
    ⟨SuiteId.V192.api, covers_V192, SuiteId.V192.api_correct, SuiteId.V192.api_noPanic⟩,
    ⟨SuiteId.V192T.api, covers_V192T, SuiteId.V192T.api_correct, SuiteId.V192T.api_noPanic⟩,
    ⟨SuiteId.B192.api, covers_B192, SuiteId.B192.api_correct, SuiteId.B192.api_noPanic⟩⟩

end Sylvanite.Impl.Api
