import Sylvanite.Spec.SuiteRust
import Sylvanite.Spec.Math.Final.SecureSuites
import Sylvanite.Spec.Lemmas.Code.ApiLenCode
/-! The suites, as the claims of lean/Challenge quantify over them. -/
namespace Sylvanite.Claim
open Final Suites Nizk sylvanite_core

/-- What a claim needs to know of a suite. -/
structure Row where
  /-- The constants in code/core/src/suites.rs. -/
  rust : params.Suite
  (P : Params) (C : Consts P)
  /-- The extension field of the client's proof, and the parameters of both proofs. -/
  F : Type
  [field : Field F] [finite : Fintype F] [algebra : Algebra (ZMod P.q) F]
  (cl : ClientCfg P F) (key : KeyCfg P)
  D : Data C (proofs C.hashes cl key)
  [columns : Nonempty (Fin (C.suite (proofs C.hashes cl key)).P.m)]
  /-- The loss of the reduction, the bits of privacy per session and of soundness per rejected response. -/
  (K b e : ℕ)
  /-- The bits of failure of Blind and of the tag hash. -/
  (blindBits tagBits : ℕ)
  (tagged verifiable : Bool)

attribute [instance] Row.field Row.finite Row.algebra Row.columns

@[reducible] noncomputable def _root_.Sylvanite.SuiteId.row (s : SuiteId) : Row :=
  { rust := s.rust, P := s.P, C := s.C, F := s.F, cl := s.cl, key := s.key, D := s.D, K := s.K, b := s.simBits, e := s.e,
    blindBits := s.blindBits, tagBits := s.tagBits, tagged := s.tagged, verifiable := s.verifiable }

namespace Row
variable (S : Row)

/-- The constants in the bounds: without traces, with traces, and with traces against quantum adversaries. -/
noncomputable abbrev plain : Numbers := ⟨(S.K : ℕ), S.b, S.e⟩
noncomputable abbrev traced : Numbers := ⟨(S.K + 1 : ℕ), S.b - 1, S.e⟩
noncomputable abbrev qtraced : Numbers := ⟨(S.K : ℕ), S.b - 5, S.e⟩

/-- `cx` is the context that the code builds for the suite. -/
abbrev Loads (cx : params_ctx.Ctx) : Prop := params_ctx.Ctx.new S.rust = .ok cx

/-- The least and the greatest length of a request. -/
abbrev lo : ℕ := (Impl.Api.sizesN S.rust).minReq
abbrev hi : ℕ := (Impl.Api.sizesN S.rust).maxReq
end Row
end Sylvanite.Claim
