import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.HeadlineTokens
import Sylvanite.Proof.Impl.Tokens.IndSuites
import Sylvanite.Proof.Impl.Tokens.IndReal
import Sylvanite.Proof.Impl.Tokens.DeskLaws
import Sylvanite.Proof.Impl.Tokens.DeskClaims
import Sylvanite.Proof.Impl.Tokens.DeskReal
import Sylvanite.Proof.Impl.Tokens.DeskRefine
import Sylvanite.Proof.Impl.Tokens.DeskFacts
/-! The token client acts as the ideal client of Spec/Tokens/DeskIdeal.lean. Limits: Challenge/Tokens.lean, claim `desk`. -/
open ENNReal
namespace Sylvanite.Headline
open Final Suites Impl Impl.Tok Tok Tok.Ind Tok.Desk sylvanite_core
set_option maxRecDepth 8000

protected theorem _root_.Sylvanite.SuiteId.tokens_ind (s : SuiteId) (hv : s.verifiable) : TokensInd s.D s.rust.id s.kind s.plain :=
  deskShip Desk.plays Desk.refines Desk.facts (s.keeps hv) .rom <| indShip .rom (s.laws' hv) (s.host hv).1
    (fun lim P n T a b => (add_zero _).symm.trans_ge <| (s.spec_blinds _).blind lim P n 0 T a (by simpa [Count.told] using b))
    isHosted (isSimulated .rom fun H _ => (s.fine hv) H) (s.tokens_shipped hv).clients

protected theorem _root_.Sylvanite.SuiteId.q_tokens_ind (s : SuiteId) (hv : s.verifiable) (M) : TokensQInd s.D s.rust.id s.kind s.plain M 12 :=
  deskShip Desk.plays Desk.refines Desk.facts (s.keeps hv) (.qrom ..) <| indShip (.qrom ..) (s.laws' hv) (s.host hv).1
    (fun lim P n T a b => by
      simpa [Count.told, Data.qplay, Scheme.play] using (s.q_spec_blinds _ M).blind lim P n 0 T a (by simpa [Count.told] using b))
    isHosted (isSimulated (.qrom ..) fun H _ => (s.fine hv) H) (s.q_tokens_shipped hv M).clients

end Sylvanite.Headline
