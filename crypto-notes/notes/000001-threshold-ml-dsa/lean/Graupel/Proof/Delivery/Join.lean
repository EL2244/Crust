import Graupel.Proof.BindSlot
import Graupel.Proof.HeadPoly
import Graupel.Proof.RangeWitBase
import Graupel.Proof.RowsField
import Graupel.Proof.Top.KeyWorld
import Graupel.Proof.TwoSignCoreEarly
import Graupel.Proof.TwoSignLabelAll
import Graupel.Proof.TwoSignLockNine
import Graupel.Proof.TwoSignLockTen
import Graupel.Proof.TwoSignSetCount
import Graupel.Proof.TwoSignTableAll
import Graupel.Proof.TwoSignTopShape
import Graupel.Proof.TwoUpFit
import Graupel.Proof.TwoWholeWidePlan
/-! # Graupel: an inequality for the hops of the bounds on delivery in Signs and OnLuck -/
noncomputable section
namespace Graupel.Luck
open Classical Finset Function Common

theorem below_of_abs {x y d : ℝ} (h : |x - y| ≤ d) : y - d ≤ x := by
  have := le_abs_self (y - x); rw [abs_sub_comm] at this; linarith

end Graupel.Luck
