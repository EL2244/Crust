import Model.PW.Base
import Model.PW.Once
import Model.PW.Late
import Model.PW.Deal
import Model.PW.Forms
import Model.PW.Text
import Model.PW.Alg
import Model.PW.Serve
import Model.PW.Top
import Model.PW.Shift
import Model.PW.Shut
import Model.PW.Low
import Model.PW.Rows
import Model.PW.Bud
namespace E2E.PW
open Skel Skel.U PF2

theorem front : StFront := fun E k n A O =>
  Rat.le_trans (late E k n A O) (Rat.le_trans (toTop dealt forms texts E k n A O) (Rat.le_trans
    (onceLe _ _ _ cellLaw cell0 cellIx cell_mass (by decide +kernel) _ ind ind_nonneg) (shift bits alg served E k n A O)))
theorem mid : StMid := fun E k n A O => Rat.le_trans (toShut bits texts E k n A O) (toLow E k n A O)

end E2E.PW
