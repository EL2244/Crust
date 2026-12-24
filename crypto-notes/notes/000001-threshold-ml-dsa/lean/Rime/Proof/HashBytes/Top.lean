import Rime.Proof.Bound.Join
import Rime.Proof.HashBytes.All
import Rime.Proof.KeyGeneration.Inner
import Rime.Proof.KeyGeneration.ShellTop
import Rime.Proof.Sessions.All
namespace Rime.Whole
theorem claims : Claims := claims_from (Bound.claims_of (Keygen.claims_of tools (Keygen.shell tools)) (Share.sessions tools)).1
end Rime.Whole
