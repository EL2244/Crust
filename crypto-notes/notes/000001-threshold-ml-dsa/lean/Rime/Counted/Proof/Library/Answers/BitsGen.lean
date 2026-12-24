import Common.Hops.Proof.Eval
import Quantum.Proof.BaseServe
import Rime.Counted.Proof.Library.Field.Base
import Rime.Counted.Proof.Library.IntPad
import Rime.Counted.Proof.Library.ShapeRecMore
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
open Cost
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Rime.Counted.Library.Programs.Ans
open Classical Shared.Games Shared.GamesRime Rime.Counted.Library.Named Cost.Val Common
open Cost.Data (code)
variable {Q' Z : Type} [Data Q']
  {e : Z → ℕ × Val}

theorem small_size (n : ℕ) : 256 * n.size ≤ n + 2048 := by
  rcases le_or_gt n.size 8 with h | h
  · omega
  · obtain ⟨k, e⟩ : ∃ k, n.size = k + 9 := ⟨n.size - 9, by omega⟩
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : 2 ^ (k + 8) ≤ n := Nat.lt_size.1 (by omega)
    rw [pow_add] at h2; omega
end Rime.Counted.Library.Programs.Ans
