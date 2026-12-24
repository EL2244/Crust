import Common.Hops.Proof.Eval
import Common.Tools.Encoding
import Common.Tools.Prog
import Shared.Gauss.Lemmas.GadgetFreshGraupel
noncomputable section
namespace Graupel.Proof.Hops.Core
open Classical Finset Function Common
open scoped ENNReal
def muOf (h : Bytes → Out) (k : PK) (m : Bytes) : Bytes := take 64 (h (take 64 (h k.encode) ++ m))
def highOf (h : Bytes → Out) (k : PK) (y : Sig) : Vec 6 (ZMod 16) :=
  fun i => useHint (y.h i) ((k.A.app y.z - scale (sampleInBall (h y.ct)) fun i => ((k.t1 i).val * 2 ^ 13 : Fq)) i)
theorem length_muOf (h k m) : (muOf h k m).length = 64 := by rw [muOf, length_take64]
theorem map_decide (p : PMF Prop) : (p.map fun b => decide b) true = p True := by
  rw [PMF.map_apply]
  exact (tsum_eq_single True fun b hb => if_neg fun h => hb (eq_true (of_decide_eq_true h.symm))).trans (if_pos (by simp))
theorem pure_le {a b : Bool} (h : a → b) : (PMF.pure a : PMF Bool) true ≤ (PMF.pure b : PMF Bool) true := by
  cases a <;> cases b <;> simp at h ⊢
end Graupel.Proof.Hops.Core
