import Sylvanite.Spec.Suite
import Sylvanite.Spec.SuiteRust
import Sylvanite.Proof.HeadlineTokens
import Sylvanite.Proof.HeadlineTokensLeak
import Sylvanite.Proof.Impl.Tokens.QLists
import Sylvanite.Proof.Math.Leak.QPairSuites
/-! Steps towards the claims of Challenge/Tokens.lean, which states their limits. -/
namespace Sylvanite.Headline
open Final Suites Impl Impl.Tok sylvanite_core
set_option maxRecDepth 8000

protected theorem _root_.Sylvanite.SuiteId.q_tokens_red (s : SuiteId) (hv : s.verifiable) (pk π M) :
    let k : Tok.Kind := s.kind
    Tok.QLists k s.plain s.qloss M ((s.pair hv) pk π id) (s.D.spec.mapLeak id) (s.D.qplay id M) ∧
    (Code.QHolds s.D s.rust.id fun Γ => Tok.QLists k s.plain s.qloss M ((s.pair hv) pk π Code.noAttempt)
      (s.D.spec.mapLeak Code.noAttempt) Γ) ∧
    Tok.QListsShip k s.plain s.qloss M s.D s.rust.id ((s.pair hv) pk π Code.noAttempt) ∧
    Tok.QLists k s.qtraced s.qloss M ((s.pairL hv) pk π) s.D.specL (s.D.specL.play s.D.good (Qrom M)) :=
  have l : Tok.Laws s.D.spec (2 ^ 31) := s.data ▸ Tok.plain_laws (T := s.setting) s.clientLaws
  have l' : Tok.Laws s.D.specL (2 ^ 31) := s.data ▸ leak_laws (T := s.setting) (Tok.plain_laws s.clientLaws)
  have m := plain_matches (k := s.kind) s.setting (by cases s <;> first | exact absurd hv (by decide) | decide +kernel) (by cases s <;> first | exact absurd hv (by decide) | decide)
    (by cases s <;> first | exact absurd hv (by decide) | decide +kernel) (by cases s <;> first | exact absurd hv (by decide) | decide +kernel) (by cases s <;> rfl) (by cases s <;> first | exact absurd hv (by decide) | decide +kernel)
  have x {L} (f : ℕ → L) := qlists (X := M) (l.mapLeak f) (Matches.mapLeak m f) ((s.pair_holds hv) pk π f)
  ⟨x _, Code.qholds (D := s.D) (fun O h => @SuiteId.code O h s _) (x _), qlistsShip (s.on hv) (x _),
    qlists l' (s.leak_tokens hv).1 ((s.pairL_holds hv) pk π)⟩

end Sylvanite.Headline
