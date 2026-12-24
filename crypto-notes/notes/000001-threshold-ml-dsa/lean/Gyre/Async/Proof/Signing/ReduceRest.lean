import Gyre.Async.Proof.Arith.Base2
import Gyre.Async.Proof.Model.BasicStep
import Common.Tools.Mean
open Common Common.Coin
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Classical
open Common (mean ind mean_congr mean_const mean_unif_prod mean_comm ind_le_one)
open scoped ENNReal
variable {β : Type}

theorem prob_unif [Fintype β] [Nonempty β] (f : β → Coin.P Bool) (T : Table) :
    prob (Coin.unif β >>= f) T = mean (Common.unif β) fun b => prob (f b) T := prob_unif_bind β f T

theorem prob_pure (b : Bool) (T : Table) : prob (pure b) T = ind ((pure b : Coin.P Bool) = pure true) := by
  cases b
  · have : (pure false : Coin.P Bool) ≠ pure true := fun h => Bool.false_ne_true (Coin.Prog.ret.inj h)
    simp only [ind, this, if_false]
    exact (PMF.pure_apply_of_ne _ _ (by decide))
  · simp only [ind, if_true]
    exact PMF.pure_apply_self _

end Gyre.Async.Base
