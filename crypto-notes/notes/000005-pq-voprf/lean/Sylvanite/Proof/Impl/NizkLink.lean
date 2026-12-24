import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.Impl.NizkLinkGen
import Sylvanite.Proof.Impl.NizkLinkNum
import Sylvanite.Proof.Impl.NizkClientSuites
import Sylvanite.Proof.Impl.NizkPkLinkSuites
import Sylvanite.Proof.Impl.NizkPkSuites
/-! For each suite, the proof-system code refines the two proof systems. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Suites

protected theorem _root_.Sylvanite.SuiteId.link (s : SuiteId) (cx : params_ctx.Ctx) (wf : Ctx.WF cx s.C) (e : cx.s = s.rust) :
    Nonempty (Link wf s.fits s.proofFits) :=
  ⟨nizkLink wf _ _ (e ▸ s.clAgrees) s.clSize.1 s.clSize.2
    (keyVerifyOk wf _ _ (e ▸ s.pkAgrees) s.pkLinkOk) (keyProveOk wf _ _ (e ▸ s.pkAgrees) s.pkLinkOk)⟩

end Sylvanite.Impl
