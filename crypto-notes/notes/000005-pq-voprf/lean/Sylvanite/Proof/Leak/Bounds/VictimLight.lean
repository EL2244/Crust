import Sylvanite.Proof.Leak.Bound.HintsTrie
import Sylvanite.Proof.Leak.Bound.More
/-! `with_outs` without outputs. -/
open sylvanite_core Aeneas.Std Sylvanite.Leak Sylvanite.Leak.Bound
set_option linter.unusedVariables false
namespace Sylvanite.Leak.Bound
bound_theorem noOuts : ∀ [Wt] (m : alloc.vec.Vec (alloc.vec.Vec U8)) (o : Slice (alloc.vec.Vec U8)),
  m.val.length ≤ 4 → o.val.length ≤ 1 → All (fun v => v.val.length ≤ 1) o.val →
  B (sylvanite_reduce.layer.with_outs m o) (Of.sylvanite_reduce.layer.with_outs.tr m o) (fun _ => True) _

theorem Hint.sylvanite_reduce.layer.with_outs [Wt]
    (m : alloc.vec.Vec (alloc.vec.Vec U8)) (o : Slice (alloc.vec.Vec U8)) (hm : m.val.length ≤ 4)
    (ho : o.val.length ≤ 0) : B (_root_.sylvanite_reduce.layer.with_outs m o)
      (Of.sylvanite_reduce.layer.with_outs.tr m o) (fun _ => True) ⟨16, 128, 0, 0⟩ :=
  (noOuts m o hm (by omega) (by rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 ho)]; exact All.nil _)).cost
    (by simp only [Cost.Le]; omega)
end Sylvanite.Leak.Bound
