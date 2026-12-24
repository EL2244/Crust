import Rime.BoundSessions.Proof.Sessions.ShareApart
import Rime.BoundSessions.Proof.Sessions.ShareBox
import Rime.BoundSessions.Proof.Sessions.ShareDrawTop
import Rime.BoundSessions.Proof.Sessions.ShareFlatTop
import Rime.BoundSessions.Proof.Sessions.ShareHideTop
import Rime.BoundSessions.Proof.Sessions.ShareRedraw
import Rime.BoundSessions.Proof.Sessions.ShareSplitBirth
import Rime.BoundSessions.Proof.Sessions.ShareTop
namespace Rime.BoundSessions.Share
theorem sessions_of (T : Tools) (h : Factors) : Sessions :=
  join (splits T) (clashes T) (draws T) (seals T) (redraws T) (parts T) h (Mk.evens T) (Mk.flats T) (boxes T)
end Rime.BoundSessions.Share
