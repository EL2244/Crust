import Sylvanite.Proof.Impl.ProtoTop
import Sylvanite.Proof.Impl.ProtoKeys
import Sylvanite.Proof.Impl.ProtoShort
import Sylvanite.Proof.Impl.ProtoErr
import Sylvanite.Proof.Impl.ProtoEval
import Sylvanite.Proof.Impl.ProtoBlind
import Sylvanite.Proof.Impl.ProtoServe
import Sylvanite.Proof.Impl.ProtoFinal
import Sylvanite.Proof.Impl.ProtoNew
/-! The refinement for every suite, given the refinement of the proof-system code. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Consts

theorem Env.refines (E : Env) : E.Refines where
  generate := generate_spec E
  validate := validate_spec E
  shorten := shorten_spec E
  loadShort := load_short_spec E
  shortAgrees := short_agrees E
  errors := errorKinds E
  loadSk := load_sk_spec E
  putEk := putEk_spec E
  loadEk := loadEk_spec E
  blind := Blind.blind_spec E
  blindEvaluate := blindEvaluate E
  finalize := finalize E
  evaluate := evaluate_spec E

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} {h : C.Fits} {f : ProofFits c k}

theorem verified_of {s : params.Suite} {lam a w β : ℕ}
    (hnew : params_ctx.Ctx.new s ⦃ cx => cx.s = s ∧ Ctx.WF cx C ⦄)
    (hl : ∀ cx (wf : Ctx.WF cx C), cx.s = s → Nonempty (Link wf h f))
    (hc : c.Ok) (hk : k.Ok lam a) (hN : P.NoWrap) (hB : (C.full c k).Bounded w β) :
    Verified s C h f := by
  obtain ⟨cx, e, hs, wf⟩ := WP.spec_imp_exists hnew
  obtain ⟨L⟩ := hl cx wf hs
  exact ⟨cx, e, L.env.refines.correct (L.good hc hk hN hB), L.env.refines.noPanic, wf, L,
    L.env.refines, L.plays L.env.refines⟩

end Sylvanite.Impl
