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
import Shared.Gauss.Lemmas.WhiteoutGESib
/-! # Graupel: the scale of the second part of the nonce

The second part of the response in the clear is the sum of three independent values: a coordinate of the nonce, the
signers' noise, and a coefficient of c (s2 - t0). This file bounds the scale of the first. NarrowSize multiplies the
exponential moments of the three and bounds the tail, and `narrowOnes` in IdealXTop gives its values by the number of
signers. -/
noncomputable section
namespace Graupel.Luck.Tail
open Classical Finset Real Common
open Common (mean ind mean_mono mean_mul mean_sum mean_add mean_comm mean_bind' mean_pure')
open Shared.Mldsa.Sib3 (ball)
open scoped ENNReal
attribute [local irreducible] Shared.Mldsa.Sib3.ball

/-- The scale of the second part of the nonce. -/
def lift : ℝ := q * 32876 / P4
theorem lift_mem : 0 ≤ lift ∧ lift ≤ 0.78785 := by
  have : (P4 : ℝ) = 769 ^ 4 := by norm_num [P4, P4, P]
  rw [lift, this]; norm_num [q]
end Graupel.Luck.Tail
