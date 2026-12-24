import SelfTarget.RedDef
import SelfTarget.InjDef
/-! Inverse maps. -/
namespace Threshold.Target
open Classical
variable {K V : Type} {ι : K → V} {b : V → Option K}
theorem Inverse.one (h : Inverse ι b) (k k' : K) (e : ι k = ι k') : k = k' :=
  Option.some.inj (((h k _).2 e).symm.trans ((h k' _).2 rfl))
theorem seek_inverse [MM.FinT K] (h : ∀ k k', ι k = ι k' → k = k') : Inverse ι (seek ι) := fun k v =>
  ⟨fun e => of_decide_eq_true (List.find?_some (p := fun k => decide (ι k = v)) e), fun e => by
    cases z : seek ι v with
    | none => exact absurd (decide_eq_true e) (List.find?_eq_none.1 z k (MM.mem_univ k))
    | some k' => rw [h k k' (e.trans (of_decide_eq_true (List.find?_some (p := fun k => decide (ι k = v)) z)).symm)]⟩
end Threshold.Target
