import Rime.Estimates.Proof.Sessions.Apart
import Rime.Estimates.Proof.Sessions.Box
import Rime.Estimates.Proof.Sessions.DrawTop
import Rime.Estimates.Proof.Sessions.FlatTop
import Rime.Estimates.Proof.Sessions.HideTop
import Rime.Estimates.Proof.Sessions.Redraw
import Rime.Estimates.Proof.Sessions.SplitBirth
import Rime.Estimates.Proof.Sessions.Top
namespace Rime.Estimates.Rest.Share
theorem sessions_of (T : Tools) (h : Factors) : Sessions :=
  join (splits T) (clashes T) (draws T) (seals T) (redraws T) (parts T) h (Mk.evens T) (Mk.flats T) (boxes T)
end Rime.Estimates.Rest.Share
