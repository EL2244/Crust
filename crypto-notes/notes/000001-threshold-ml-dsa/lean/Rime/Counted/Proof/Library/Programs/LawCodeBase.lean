import Common.Hops.Proof.Eval
import Cost.Proof.BoxDraw
import Quantum.Proof.BaseServe
import Rime.Counted.Proof.Library.Field.Base
import Rime.Counted.Proof.Library.IntPad
import Rime.Counted.Proof.Library.ShapeRecMore
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 2100
namespace Rime.Counted.Library.Programs.Code
open Classical Shared.Games Shared.GamesRime Rime.Counted.Library.Named Common Cost.Val
open Cost.Data (code)
open scoped ENNReal

theorem code_bytes {k x : ℕ} (h : x < 2 ^ (8 * k)) :
    code (fun i : Fin k => Fin.ofNat 256 (x / 256 ^ i.val)) = num (x + 1 * 2 ^ (8 * k)) := by
  rw [show (fun i : Fin k => Fin.ofNat 256 (x / 256 ^ i.val)) = bytesOf k x from funext fun i => Fin.ext (by simp [pow8])]
  change num (Cost.pack _) = _
  rw [pack_eq, body_bytesOf h, List.length_ofFn, one_mul]

end Rime.Counted.Library.Programs.Code
