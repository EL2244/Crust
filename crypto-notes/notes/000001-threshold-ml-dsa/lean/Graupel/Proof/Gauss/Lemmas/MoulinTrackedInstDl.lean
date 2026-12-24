import Graupel.Proof.Gauss.Lemmas.MoulinTrackedInstDefs
import Shared.Gauss.Lemmas.ExpLinkDiv
import Shared.Gauss.Lemmas.MaskShamirGraupel

open MeasureTheory
open scoped BigOperators Matrix ENNReal Classical

namespace Mldsa.MoulinTracked.Inst
open Mldsa.MoulinTracked

theorem prime_Pm : Nat.Prime Pm :=
  Shared.Mldsa.ExpLink.pratt Pm 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 8380417]
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      (by norm_num : Nat.Prime 2), (by norm_num : Nat.Prime 3), (by norm_num : Nat.Prime 5),
      (by norm_num : Nat.Prime 8380417), and_self]) (by decide +kernel)
instance : Fact (Nat.Prime Pm) := ⟨prime_Pm⟩

end Mldsa.MoulinTracked.Inst
