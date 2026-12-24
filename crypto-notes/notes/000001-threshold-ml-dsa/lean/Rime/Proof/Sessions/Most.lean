import Rime.Proof.Sessions.Apart
import Rime.Proof.Sessions.Box
import Rime.Proof.Sessions.DrawTop
import Rime.Proof.Sessions.FlatTop
import Rime.Proof.Sessions.HideTop
import Rime.Proof.Sessions.Redraw
import Rime.Proof.Sessions.SplitBirth
import Rime.Proof.Sessions.Top
namespace Rime.Share
theorem sessions_of (T : Tools) (h : Factors) : Sessions :=
  join (splits T) (clashes T) (draws T) (seals T) (redraws T) (parts T) h (Mk.evens T) (Mk.flats T) (boxes T)
end Rime.Share
