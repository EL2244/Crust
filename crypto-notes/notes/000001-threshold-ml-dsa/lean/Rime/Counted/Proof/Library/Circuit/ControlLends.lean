import Common.Hops.Proof.Eval
import Cost.Proof.Table
import Rime.Counted.Proof.Library.Circuit.ControlFits
import Rime.Counted.Proof.Library.Field.Base
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
noncomputable section
set_option exponentiation.threshold 1100
namespace Cost.Circuit
open Classical Shared.Games Shared.GamesRime Common Cost.Val
open Cost.Data (code)

theorem bits_full (n : ℕ) : ∃ v, (Shape.bits n).Holds v := ⟨num 0, bits_iff.2 (Nat.zero_le _)⟩
end Cost.Circuit
