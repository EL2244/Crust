import Refine.MoulinHelped.Core.Proof.Field.F4
noncomputable section
namespace Refine.Helped
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core
open Refine.Helped.Small (F4 vals4 elem4)

@[step] theorem f4_at_spec (values : Slice field.Fp) (i : Usize) (hi : 4 * i.val + 4 ≤ values.val.length)
    (hv : ∀ x ∈ values.val, FpOk x) :
    field.F4.at values i ⦃ r => F4Ok r ∧ ∀ c : Fin 4,
      cell4 r c = values.val[4 * i.val + c.val]'(by omega) ⦄ := by
  unfold field.F4.at
  step*
  refine ⟨fun c => ?_, fun c => ?_⟩
  all_goals fin_cases c
  all_goals simp_all [cell4]
end Refine.Helped
