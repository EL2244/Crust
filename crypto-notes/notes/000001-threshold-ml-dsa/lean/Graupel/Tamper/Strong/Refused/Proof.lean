import Graupel.Tamper.Strong.Refused.Statement
import Graupel.Tamper.Strong.Refused.Points
import Graupel.Tamper.Refused.Proof
import Graupel.Tamper.Strong.Main
/-! # The bounds by points after a change, behind the swap -/
noncomputable section
namespace Graupel.Tamper.Strong.Refused.Proof
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused Graupel.Tamper.Refused.Deaf
open Graupel.Release.Marks (pointGoal)
theorem carries : Carries := fun E F T N => by
  refine ⟨fun C test A => ⟨Prog.Same.pr ?_ _, Prog.Le.pr _ (Prog.Le.bind fun y => Prog.Le.bind fun r => le_and _ (point_le F T N _ _ _))⟩,
    fun A x => ⟨fun _ => calls_swapBy (Tamper.Refused.Deaf.marks F T N fun _ _ _ => rfl), fun _ => calls_swapBy (Tamper.Refused.Deaf.marks F T N fun _ _ _ => rfl),
      fun _ => leaves_swapBy⟩, fun B q d h u => ?_⟩
  · exact Threshold.Refused.Proof.same_leaves (P := fun y => void y.2.1.2.2 = y.2.1.2.2) (Leaves.map _ (opening_void F T N C)) fun y e =>
      .of_eq ((followsAt F T N C test).same A y.1 (congrArg (fun g => ((y.2.1.1, y.2.1.2.1, g), y.2.2)) e) fun r =>
        (fun won => (r.2.1.1 ∧ Short r.2.1.2.1) ∧ won) <$> pointGoal F T N (blank r.2.2) r.1 r.2.1.2.2)
  · have l := lifts_swapBy (Tamper.Refused.Deaf.marks F T N fun _ _ _ => rfl) (passes F T N) u
    exact ⟨l.1, l.2, fun _ _ => leaves_inside⟩
theorem carried {test : ∀ {E}, Release.Test E} {k} (b : Strong.UnforgeableBy test k ∧ QuantumUnforgeableBy test k) :
    UnforgeableBy test k := fun E F T N C ε a₁ a₂ a₃ a₄ a₅ => by
  obtain ⟨x, y, z⟩ := carries E F T N
  refine ⟨fun A qH M n f => (x C _ A).1.trans_le (b.1 E F T N C ε _ qH M n a₁ a₂ a₃ a₄ a₅ fun i =>
    ⟨(y A i).1 _ (f i).1, (y A i).2.1 _ (f i).2.1, (y A i).2.2 _ (f i).2.2⟩), fun B q d h M n u f => ?_⟩
  obtain ⟨c, s, l⟩ := z B q d h u
  refine ((x C _ _).1.trans ?_).trans_le (b.2 E F T N C ε _ q d h M n a₁ a₂ a₃ a₄ a₅ c fun i =>
    ⟨((s i).calls_iff M).1 ((y _ i).2.1 _ (f i).1), l _ i (f i).2⟩)
  exact Prog.Same.pr (.right _ fun _ => .left (.serve (.of_alike (s _)) _ _) _) _
end Graupel.Tamper.Strong.Refused.Proof
