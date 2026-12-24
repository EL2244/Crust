import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Spec.Code.Final.Suites
import Sylvanite.Proof.Impl.Final.Api
import Sylvanite.Proof.Impl.Verified
import Sylvanite.Proof.Impl.HashInst
import Sylvanite.Proof.Impl.Api
import Sylvanite.Proof.Math.Protocol.WireTheorems
/-! The API refines `scheme` in each suite. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Code
open Final Bridge Hash Nizk Consts Suites

/-- The code of suite `id` with its hash functions answering from `O`. -/
noncomputable def code (id : U8) (twice : Bool) (S : Scheme Bytes (RB Bytes Block) ℕ)
    (O : Bytes → Block) : Scheme Bytes (RB Bytes Block) (Option Bool) :=
  (@apiCalls O (Hashing.oracle O) id twice).scheme S

/-- For every function `O`, the code over `O` refines `S` under `O`. -/
def CodeRefines (id : U8) (S : Scheme Bytes (RB Bytes Block) ℕ) : Prop :=
  ∀ twice O, Nonempty ((code id twice S O).Refines (S.mapLeak noAttempt) O)

omit [Hashing 𝒪] in
theorem codeRefines_of {id S} (h : ∀ O, @ApiRefines O (Hashing.oracle O) id S) : CodeRefines id S :=
  fun twice O => h O twice

theorem apiRefines_of {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P} {h : C.Fits} {f : ProofFits c k} {s n}
    (v : Verified s C h f) {lam a₀} (hk : k.Ok lam a₀) (a : Api.Refines s n) (cm : Api.Common)
    (dv : Derives) (h1 : n.maxPk < 2 ^ 20) (h2 : n.maxReq < 2 ^ 20) (Good) :
    ApiRefines s.id (spec (C.codec (proofs C.hashes c k) (C.clCodec c).words (C.pkCodec k).words)
      Good (bridge h (proofBytes h f))) := by
  obtain ⟨cx, e, -, -, wf, L, R, -⟩ := v
  obtain ⟨cx', e', hs, a1, -, a2, a3, a4⟩ := a
  cases Result.ok_injective (e.symm.trans e')
  rw [← L.codec_env, ← hs]
  exact fun twice => ⟨api_refines (E := L.env) ⟨rfl, R, L.wfCl, L.wfPk, a1, a2, a3, a4, cm, dv, h1, h2⟩
    (fun _ _ _ _ _ => det_prove ..) (KeyCfg.sys_costs hk C.hashes).det twice⟩

theorem derives : Derives := fun i m l => WP.spec_mono (Api.api_common.deriveSeed i m l) fun
  | .Ok _, h => h.2
  | .Err _, h => h.1

protected theorem _root_.Sylvanite.SuiteId.code_of (s : SuiteId) (a : Api.Refines s.rust (Api.sizesN s.rust)) (Good) :
    ApiRefines s.rust.id (spec s.codec Good s.bridge) :=
  apiRefines_of s.verified s.keyOk a Api.api_common derives (by cases s <;> decide +kernel)
    (by cases s <;> decide +kernel) Good

/-- **The API refines the specification**, for every hash function. -/
protected theorem _root_.Sylvanite.SuiteId.code (s : SuiteId) (Good) : ApiRefines s.rust.id (spec s.codec Good s.bridge) :=
  s.code_of s.api Good

omit [Hashing 𝒪] in
protected theorem _root_.Sylvanite.SuiteId.codeRefines (s : SuiteId) (hv : s.verifiable) (Good) : CodeRefines s.rust.id (spec s.codec Good s.bridge) :=
  codeRefines_of fun O => @SuiteId.code O (Hashing.oracle O) s Good

end Sylvanite.Impl.Code
