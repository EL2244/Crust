import Common.Hops.Proof.Eval
import Graupel.Proof.BindSlot
import Graupel.Proof.Gauss.Core.OneJoinBase
import Graupel.Proof.HideSpec
import Graupel.Proof.Oracle.Lifted.Base
import Graupel.Proof.RangeWitBase
import Graupel.Proof.RowsField
import Graupel.Proof.SignLabelLab
import Graupel.Proof.Signer.WCDitherCoset
import Graupel.Proof.UpPadSpec
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Circuit.Base1Graupel
open Common
noncomputable section
namespace Graupel.Proof.Actual.Wit
open Classical Finset Function
open Graupel.Proof.Games
open Graupel (RQ)
open Graupel.Proof.Bind (Slot)
open Graupel.RingOk (basis)
set_option maxRecDepth 100000

theorem gauss_mem {s : ℝ} (hs : 0 < s) (z : ℤ) : z ∈ (gauss s).support := by
  rw [PMF.mem_support_iff, Gauss.gauss_apply hs.ne', ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact div_pos (Gauss.rho_pos ..) (Gauss.theta_pos hs _)
end Graupel.Proof.Actual.Wit
