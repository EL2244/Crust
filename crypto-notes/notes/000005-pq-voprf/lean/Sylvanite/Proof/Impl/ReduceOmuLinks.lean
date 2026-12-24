import Sylvanite.Spec.Suite
import Sylvanite.Proof.Impl.ReduceOmuInv
import Sylvanite.Proof.Impl.NizkLink
/-! For each suite, links for all hash functions. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
open Nizk Suites

protected noncomputable def _root_.Sylvanite.SuiteId.omuLinks (s : SuiteId) (cx : params_ctx.Ctx) (wf : Ctx.WF cx s.C) (e : cx.s = s.rust) :
    Links wf s.fits s.proofFits where
  L O := letI := Hashing.oracle O
    nizkLink wf _ _ (e ▸ s.clAgrees) s.clSize.1 s.clSize.2
      (keyVerifyOk wf _ _ (e ▸ s.pkAgrees) s.pkLinkOk) (keyProveOk wf _ _ (e ▸ s.pkAgrees) s.pkLinkOk)
  ha := e ▸ s.clAgrees
  pa := e ▸ s.pkAgrees
  po := s.pkLinkOk
  ok _ _ _ h := h
  mx _ _ _ h := h

end Sylvanite.Impl
