import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Refine.MoulinCore.Proof.Secret
import Refine.MoulinHelped.Core.Proof.Field.Wide
import Refine.MoulinHelped.Core.Proof.Statistic.Base
import MoulinHelped.Model.Fast
import MoulinHelped.Proof.Game.Field.Small
open MoulinHelped
/-! # The code's sums of a short phase in the model's terms -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof
open Refine.Helped.Small (F4 vals4 elem4)
open Refine.Helped.Gate
open Shared.Gauss (conj)
variable {G : Setup} (t : MoulinHelped.Task G)

/-- The code's gap is testGap less the mask, when the rows hold the term, the Gram values, the keys and the guards. -/
theorem gap_model (c : Shared.Gauss.Chal) (testVal : Moulin.Fp) (τ : ℕ) (o : OutputShares) :
    let X (k : ℕ) : F4 := elem4 fun a => (depositOf t τ o (377 * a.val + k)).1
    ∑ k ∈ range 256, onCross c k • X k + ∑ k ∈ range 128, onGram c k • elem4 (fun a => (o .part (128 * a.val + k)).1) + X 256 -
      testVal • elem4 (fun a => (o .macKeys a.val).1) + AdjoinRoot.root _ * (∑ j ∈ range 120 with Admitted t.row testVal j, X (257 + j) -
             elem4 (fun a => (o .macKeys a.val).1)) - elem4 (fun a => (macOf t τ o a.val).1) =
    testGap t c testVal τ o - (MacField.wide (macOf t τ o)).1 := by
  intro X
  rfl
end Refine.Helped
