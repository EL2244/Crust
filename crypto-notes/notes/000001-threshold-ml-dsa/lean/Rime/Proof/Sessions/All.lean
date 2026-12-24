import Rime.Proof.Sessions.Factor
import Rime.Proof.Sessions.Most
namespace Rime.Share
theorem sessions (T : Tools) : Sessions := sessions_of T (factors T)
end Rime.Share
