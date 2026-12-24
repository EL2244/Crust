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
namespace Graupel.Proof.Actual
open Classical Finset Function Real
open Graupel.Proof.Games
open Graupel.Reshare.Range (chance chance_mono)
open Graupel.Proof.Sign (printed)
open Graupel.Proof.Up (Setup)
open Graupel (Row)
open scoped ENNReal
set_option maxRecDepth 100000

theorem each_at {α : Type} {n : ℕ} (p : Fin n → PMF α) (i : Fin n) : (each n p).map (· i) = p i := ext_mean fun g => by
  rw [mean_map, mean_each_update _ i]
  simp only [update_self, mean_const]

theorem two_le {a b : ℝ} (h : a ≤ b) : ENNReal.ofReal (2 ^ a) ≤ .ofReal (2 ^ b) :=
  ENNReal.ofReal_le_ofReal (rpow_le_rpow_of_exponent_le one_le_two h)
theorem twice (a : ℝ) : ENNReal.ofReal (2 ^ a) + .ofReal (2 ^ a) = .ofReal (2 ^ (a + 1)) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), rpow_add two_pos, rpow_one, mul_two]

end Graupel.Proof.Actual
