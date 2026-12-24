import Common.Hops.Proof.Eval
import Quantum.Proof.BaseServe
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Proof.Packed.Base
open Common
noncomputable section
namespace MoulinMajority.Find
open Classical Finset Shared.Games Moulin.Proof
open scoped ENNReal

theorem mean_unif_ite {X : Type} [Fintype X] [Nonempty X] (p : X → Prop) [DecidablePred p] :
    mean (unif X) (fun e => if p e then 1 else 0) = ENNReal.ofReal ((univ.filter p).card / Fintype.card X) := by
  simp only [mean, unif, PMF.uniformOfFintype_apply, tsum_fintype, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    div_eq_mul_inv]

end MoulinMajority.Find
