import Rime.BoundSessions.Proof.Sessions.ShareFactor
import Rime.BoundSessions.Proof.Sessions.ShareMost
namespace Rime.BoundSessions.Share
theorem sessions (T : Tools) : Sessions := sessions_of T (factors T)
end Rime.BoundSessions.Share
