import NistP.Models.Portable.Digits
import NistP.Spec.Params

/-! # The schedule checker accepts the portable combs -/
namespace NistP.Models.Portable
open NistP.Sched

theorem certified384 : Certified shape384.schedule params384.n (.odd 384) 1 1 [] :=
  ⟨by decide +kernel, by decide, [⟨2 ^ 383, 2 ^ 383 + (params384.n - 1) / 2 - 1, 383⟩], [],
    by decide +kernel, rfl, by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    decide +kernel⟩

theorem certified521 : Certified shape521.schedule params521.n (.odd 528) 1 1 [] :=
  ⟨by decide +kernel, by decide, [⟨2 ^ 527, 2 ^ 527 + (params521.n - 1) / 2 - 1, 520⟩], [],
    by decide +kernel, rfl, by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    decide +kernel⟩

end NistP.Models.Portable
