import Common.Hops.Proof.Eval
import Graupel.Proof.BindSlot
import Graupel.Proof.Gauss.Core.OneJoinBase
import Graupel.Proof.Oracle.Lifted.Base
import Graupel.Proof.RangeWitBase
import Graupel.Proof.RowsField
import Graupel.Proof.Signer.WCDitherCoset
import Graupel.Statement.Reductions.Ciphertexts
import Graupel.Statement.Reductions.Commitments
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Circuit.Base1Graupel
noncomputable section
namespace Graupel.Proof.Actual
open Classical Finset Function Common
open Graupel.Proof.Games
open Graupel.Reshare.Range (chance)
open Graupel.Proof.Sign (Top)
open Graupel.Proof.Up (Keys Setup)
open Graupel (Within)
open Graupel (RQ)
open scoped ENNReal

theorem rounded_eq : round (realQ / q) = roundedQuotient q := by
  rw [round_eq, Int.floor_eq_iff, show roundedQuotient q = 19575458220869734392156412824928040410950604 by decide +kernel]
  norm_num [realQ]
end Graupel.Proof.Actual
