import Rime.Mldsa87.Masked.Proof.Sessions.Apart
import Rime.Mldsa87.Masked.Proof.Sessions.Box
import Rime.Mldsa87.Masked.Proof.Sessions.DrawTop
import Rime.Mldsa87.Masked.Proof.Sessions.FlatTop
import Rime.Mldsa87.Masked.Proof.Sessions.HideTop
import Rime.Mldsa87.Masked.Proof.Sessions.Redraw
import Rime.Mldsa87.Masked.Proof.Sessions.SplitBirth
import Rime.Mldsa87.Masked.Proof.Sessions.Top
namespace Rime.Mldsa87.MaskedForm.Share
theorem sessions_of (T : Tools) (h : Factors) : Sessions :=
  join (splits T) (clashes T) (draws T) (seals T) (redraws T) (parts T) h (Mk.evens T) (Mk.flats T) (boxes T)
end Rime.Mldsa87.MaskedForm.Share
