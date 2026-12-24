import Rime.Mldsa87.Proof.Stamped.Box
import Rime.Mldsa87.Proof.Stamped.DrawTop
import Rime.Mldsa87.Proof.Stamped.Factor
import Rime.Mldsa87.Proof.Stamped.FlatTop
import Rime.Mldsa87.Proof.Stamped.HideTop
import Rime.Mldsa87.Proof.Stamped.Join
import Rime.Mldsa87.Proof.Stamped.Move
import Rime.Mldsa87.Proof.Stamped.Name
import Rime.Mldsa87.Proof.Stamped.Open
import Rime.Mldsa87.Proof.Stamped.SplitBirth
import Rime.Mldsa87.Proof.Stamped.Stamp
import Rime.Mldsa87.Proof.Stamped.Stop
import Rime.Mldsa87.Proof.ToolTop
namespace Rime.Mldsa87.Share
theorem sessions_of (T : Tools) (K : Kit.All) : Sessions :=
  join (splits T) (clashes T) (draws T) (seals T) (moves T) (factors T) (stamps T) (stops_le T) (evens T) (flats T)
    (opens T K) (names T K) (boxes T)
theorem sessions : Sessions := sessions_of tools Kit.all
end Rime.Mldsa87.Share
