import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.Leak.Final.ModeMatch
import Sylvanite.Proof.Leak.Final.Few
import Sylvanite.Proof.Leak.Final.Claims
import Sylvanite.Proof.Leak.Code.Top
import Sylvanite.Proof.Impl.Final.Suites
import Sylvanite.Proof.Math.Final.SecureSuites
/-! The traced API refines the specification in each suite. -/
open Aeneas Aeneas.Std sylvanite_core
namespace Sylvanite.Impl.Code
open Final Bridge Hash Nizk Consts Suites Leak
variable [δ : Dict]

theorem tracedMatches_of {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P} {h : C.Fits} {f : ProofFits c k} {s n cx m}
    (v : ∀ O, @LeakCode.Shows O (.oracle O) s P C K _ _ _ c k h f) {lam a₀} (hk : k.Ok lam a₀)
    (a : ∀ O, @Api.Refines O (.oracle O) s n) (tot : ∀ O, @Api.Total O (.oracle O) s.id)
    (h1 : n.maxPk < 2 ^ 20) (h2 : n.maxReq < 2 ^ 20) (Good setup) (e : params_ctx.Ctx.new s = .ok cx)
    (few : cx.s = s → (∀ O, ∃ E : @Env O (.oracle O), cxOf E = cx) → Few cx n.minReq n.maxReq m) :
    TracedMatches ⟨C.codec (proofs C.hashes c k) (C.clCodec c).words (C.pkCodec k).words, Good,
      bridge h (proofBytes h f), setup⟩ cx n.minReq n.maxReq m ∧
    ModeMatches ⟨C.codec (proofs C.hashes c k) (C.clCodec c).words (C.pkCodec k).words, Good,
      bridge h (proofBytes h f), setup⟩ cx n.minReq n.maxReq m := by
  refine ⟨fun twice O => ?_, fun twice O => ?_⟩
  all_goals
  let := Hashing.oracle O
  obtain ⟨cx', e', hs, wf, L, R, cs, ap, w⟩ := v O
  cases Result.ok_injective (e.symm.trans e')
  obtain ⟨cx', e', -, a1, -, a2, a3, a4⟩ := a O
  cases Result.ok_injective (e.symm.trans e')
  have all : ∀ O', ∃ E' : @Env O' (.oracle O'), cxOf E' = cx := fun O' => by
    let := Hashing.oracle O'
    obtain ⟨cx', e', -, wf, L, -⟩ := v O'
    exact ⟨L.env, Result.ok_injective (e'.symm.trans e)⟩
  unfold Data.specL
  dsimp only
  rw [← L.codec_env]
  first
    | exact ⟨_, ⟨api_matches (E := L.env) ⟨⟨rfl, R, L.wfCl, L.wfPk, a1, a2, a3, a4, Api.api_common, derives, h1, h2⟩,
        shows_ok C.hashes c k, cs, ap, w, all, fun O => hs ▸ tot O, few hs all⟩ Good twice (fun _ _ _ _ _ => det_prove ..)
        (KeyCfg.sys_costs hk C.hashes).det⟩⟩
    | exact ⟨_, ⟨mode_matches (E := L.env) ⟨⟨rfl, R, L.wfCl, L.wfPk, a1, a2, a3, a4, Api.api_common, derives, h1, h2⟩,
        shows_ok C.hashes c k, cs, ap, w, all, fun O => hs ▸ tot O, few hs all⟩ Good twice (fun _ _ _ _ _ => det_prove ..)
        (KeyCfg.sys_costs hk C.hashes).det⟩⟩

protected theorem _root_.Sylvanite.SuiteId.both (s : SuiteId) {cx} (e : params_ctx.Ctx.new s.rust = .ok cx) :
    TracedMatches s.D cx (Api.sizesN s.rust).minReq (Api.sizesN s.rust).maxReq (2 ^ 20) ∧
    ModeMatches s.D cx (Api.sizesN s.rust).minReq (Api.sizesN s.rust).maxReq (2 ^ 20) :=
  tracedMatches_of (fun O => @SuiteId.codeShows O (.oracle O) s) s.keyOk (fun O => @SuiteId.api O (.oracle O) s)
    (fun O => @SuiteId.api_noPanic O (.oracle O) s) (by cases s <;> decide +kernel) (by cases s <;> decide +kernel) _ _ e fun hs all => by
      have t := fun O => @SuiteId.api_noPanic O (.oracle O) s
      have i {n} (h : s.rust.id = n) : cx.s.id = n ∧ ∀ O, @Api.Total O (.oracle O) n := h ▸ ⟨hs ▸ rfl, t⟩
      cases s
      · exact Bounds.P192T.few e (by decide +kernel) (i (by decide +kernel)).1 all (i (by decide +kernel)).2
      · exact Bounds.V192.few e (by decide +kernel) (i (by decide +kernel)).1 all (i (by decide +kernel)).2
      · exact Bounds.V192T.few e (by decide +kernel) (i (by decide +kernel)).1 all (i (by decide +kernel)).2
      · exact Bounds.B192.few e (by decide +kernel) (i (by decide +kernel)).1 all (i (by decide +kernel)).2

protected theorem _root_.Sylvanite.SuiteId.modes (s : SuiteId) {cx} (e : params_ctx.Ctx.new s.rust = .ok cx) :
    ModeMatches s.D cx (Api.sizesN s.rust).minReq (Api.sizesN s.rust).maxReq (2 ^ 20) := (s.both e).2

protected theorem _root_.Sylvanite.SuiteId.tracedRefines (s : SuiteId) {cx} (e : params_ctx.Ctx.new s.rust = .ok cx) :
    TracedRefines s.D cx (Api.sizesN s.rust).minReq (Api.sizesN s.rust).maxReq (2 ^ 20) :=
  (s.modes e).refines

end Sylvanite.Impl.Code
