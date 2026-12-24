import Common.Hops.Proof.Eval
import Graupel.Proof.BindWitSizes
import Graupel.Proof.Gauss.Core.OneJoinBase
import Graupel.Proof.Oracle.Lifted.Base
import Graupel.Proof.RowsField
import Graupel.Proof.Signer.WCDitherCoset
import Graupel.Proof.TwoRowsLimbs
import Graupel.Statement.Reductions.Commitments
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Circuit.Base1Graupel
noncomputable section
namespace Graupel.Proof.Two.Rows.Wit
open Classical Finset Function Real Graupel.Proof.Rows
open Graupel.Proof.Bind (ones)

theorem red_ones : ringElement ones = 1 := by rw [ringElement, Bind.elt_ones, map_one]
end Graupel.Proof.Two.Rows.Wit
