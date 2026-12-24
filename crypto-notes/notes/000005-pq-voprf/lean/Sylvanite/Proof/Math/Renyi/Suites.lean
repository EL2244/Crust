import Sylvanite.Proof.Math.Renyi.Loss
import Sylvanite.Proof.Math.Sample.Gauss

/-! Renyi loss of the guard mask for each suite, written by tools/gen/renyi.py. The arguments are
rows, order, level L, a lower bound on the mask width squared (ladder W times 2143.08), the sum of
the groups' F2, and the loss factor. -/

namespace Sylvanite.Math.Renyi
open Spec.Sample

theorem width_sq_ge {l : Ladder} (hl : l.ok = true) :
    (((l.W : ℚ) * (214308 / 100) : ℚ) : ℝ) ≤ Sample.width l ^ 2 := by
  have := (Sample.width_sq_bounds hl).1
  push_cast; linarith

/-- At most 3.00 bits at 2^-202. -/
theorem lossOk_P192T : lossOk 432 112 202
    (Ladder.W [(9, 1), (9, 8), (9, 80), (1, 292)] * (214308 / 100))
    12118 (7962 / 1000) = true := by
  decide +kernel

/-- At most 0.49 bits at 2^-202. -/
theorem lossOk_V192 : lossOk 320 674 202
    (Ladder.W [(9, 1), (9, 8), (9, 80), (9, 740), (9, 6712), (1, 212068)] * (214308 / 100))
    30231181 (1397 / 1000) = true := by
  decide +kernel

/-- At most 0.69 bits at 2^-202. -/
theorem lossOk_V192T : lossOk 320 477 202
    (Ladder.W [(9, 1), (9, 8), (9, 80), (9, 740), (9, 6712), (1, 212068)] * (214308 / 100))
    60461739 (1605 / 1000) = true := by
  decide +kernel

/-- At most 0.49 bits at 2^-202. -/
theorem lossOk_B192 : lossOk 320 673 202
    (Ladder.W [(9, 1), (9, 8), (9, 80), (9, 740), (9, 6712), (1, 212068)] * (214308 / 100))
    30273051 (1398 / 1000) = true := by
  decide +kernel

end Sylvanite.Math.Renyi
