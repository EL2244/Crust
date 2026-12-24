import Sylvanite.Spec.Suite
import Sylvanite.Proof.Leak.Final.IndSuites
import Sylvanite.Proof.Impl.Tokens.IndIdeal
import Sylvanite.Proof.Impl.Tokens.IndClaims
import Sylvanite.Proof.Math.Tokens.SuiteLaws
/-! The laws that the simulation needs, for the plain types. -/
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok Final Suites Headline
set_option maxRecDepth 8000

protected theorem _root_.Sylvanite.SuiteId.laws' (s : SuiteId) (hv : s.verifiable) : Laws (s.D.spec.mapLeak Code.noAttempt) (2 ^ 31) :=
  Laws.mapLeak (s.data ▸ plain_laws (T := s.setting) s.clientLaws) _

protected theorem _root_.Sylvanite.SuiteId.fine (s : SuiteId) (hv : s.verifiable) (H) : Ind.Fine (s.D.sim.mapLeak Code.noAttempt) MacRom.roMac s.D.lazySpec.shorten H :=
  ⟨(s.indLaws₀.mapLeak _ H).2, ((s.secure _).laws H).2.2.1, (s.laws' hv).validate H,
    fun k m => ⟨_, Engine.roMac_eval H k m⟩, fun pk => ((s.indLaws₀ H).1.shorten pk).imp fun _ e =>
      (((s.clientLaws.reads' H).shorten pk).trans ((s.clientLaws.reads H).shorten pk).symm).trans e⟩

end Sylvanite.Impl.Tok
