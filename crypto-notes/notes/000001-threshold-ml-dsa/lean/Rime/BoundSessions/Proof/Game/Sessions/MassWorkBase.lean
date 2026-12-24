import Common.Hops.Proof.Eval
import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Rime.Model.Protocol
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
namespace Rime.BoundSessions.Model
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {α β ι : Type} {n m : ℕ}

theorem len_parties : (parties G).length ≤ G.width := by simp [parties, Setting.width]
theorem len_filter {l : List ι} {p : ι → Bool} (h : l.length ≤ n) : (l.filter p).length ≤ n := (List.length_filter_le ..).trans h
theorem len_zip {l : List ι} {l' : List α} (h : l.length ≤ n) : (l.zip l').length ≤ n := by rw [List.length_zip]; omega
theorem len_above (i : Party G) : (above i).length ≤ G.width := len_filter len_parties
theorem len_below (i : Party G) : (Rime.below i).length ≤ G.width := len_filter len_parties
theorem len_others (i : Party G) : (others i).length ≤ G.width := len_filter len_parties
theorem len_led (i : Party G) : (dealtBy i).length ≤ G.width := len_filter (Nat.le_add_left ..)
theorem len_held (i : Party G) : (held i).length ≤ G.width := len_filter (Nat.le_add_left ..)

end Rime.BoundSessions.Model
