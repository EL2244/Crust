import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Cost.Proof.LogicParts
import Rime.Counted.Proof.Library.BytesGame
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
open Common
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace Cost.Enc
open Classical Shared.Games Shared.GamesRime Cost.Val
open Cost.Data (code)
open Shared.Games.Groups (le)
variable {E : Library} {v : Val} {c : Code} {a m n : ℕ}

theorem wide {k : ℕ} (n : ℕ) (h : Ev E v k (sized a) c m) : Ev E v (le n k) (sized (8 * n + 2))
    (ap .add (ap .low c (.num (8 * n))) (ap .shl (.num 1) (.num (8 * n)))) (m + 2 * a + 4 * wd (8 * n) + 16 * n + 20) := by
  have h0 := (inferInstance : Ev E v (lit (8 * n)) _ _ _)
  have h1 := h.low h0; have h2 := (ev_num 1 2).shl (d := 8 * n) h0 le_rfl
  have h3 := (inferInstance : Ev E v (k % 2 ^ lit (8 * n) + 1 * 2 ^ lit (8 * n)) _ _ _)
  refine (h3.as fun _ t => sized_pack.2 ⟨?_, (congrArg (8 * · + 2) (length_le n k)).le⟩).le (by omega)
  rw [t.1]; exact congrArg num (by rw [pack_eq, body_le, length_le, one_mul]; rfl)
theorem length_pack (b : ℕ) (f : Fin n → ℕ) : (bitPack b f).length = n * b / 8 := by simp [bitPack]
end Cost.Enc
