import NistP.Small.Aeneas.Ways.Way
import NistP.Small.Methods.OkPortable521
namespace NistP.Small.Aeneas.Ways
set_option Elab.async false

theorem portable521x1 : Way (kit521 0 .P521) params521 Dumps.portable521x1 := by decide +kernel
theorem portable521x2 : Way (kit521 0 .P521) params521 Dumps.portable521x2 := by decide +kernel
theorem portable521x3 : Way (kit521 0 .P521) params521 Dumps.portable521x3 := by decide +kernel
theorem portable521x4 : Way (kit521 0 .P521) params521 Dumps.portable521x4 := by decide +kernel
theorem portable521x5 : Way (kit521 0 .P521) params521 Dumps.portable521x5 := by decide +kernel
theorem portable521x6 : Way (kit521 0 .P521) params521 Dumps.portable521x6 := by decide +kernel
theorem portable521x7 : Way (kit521 0 .P521) params521 Dumps.portable521x7 := by decide +kernel
theorem portable521x8 : Way (kit521 0 .P521) params521 Dumps.portable521x8 := by decide +kernel
theorem portable521x9 : Way (kit521 0 .P521) params521 Dumps.portable521x9 := by decide +kernel
theorem portable521x10 : Way (kit521 0 .P521) params521 Dumps.portable521x10 := by decide +kernel
theorem portable521 : ∀ x ∈ (ways521 .P521).zipIdx, x.1.method = x.2 + 1 ∧ Passes (kit521 0 .P521) params521 x.1 := by
  letI := exact P521
  have c {E} := combs_under (E := E) (by decide +kernel) Shadow.portable521
  simp only [ways521, List.zipIdx_cons, List.zipIdx_nil, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨by decide +kernel, portable521x1, Dumps.portable521x1_ok.1, c⟩,
    ⟨by decide +kernel, portable521x2, Dumps.portable521x2_ok.1, c⟩,
    ⟨by decide +kernel, portable521x3, Dumps.portable521x3_ok.1, c⟩,
    ⟨by decide +kernel, portable521x4, Dumps.portable521x4_ok.1, c⟩,
    ⟨by decide +kernel, portable521x5, Dumps.portable521x5_ok.1, c⟩,
    ⟨by decide +kernel, portable521x6, Dumps.portable521x6_ok.1, c⟩,
    ⟨by decide +kernel, portable521x7, Dumps.portable521x7_ok.1, c⟩,
    ⟨by decide +kernel, portable521x8, Dumps.portable521x8_ok.1, c⟩,
    ⟨by decide +kernel, portable521x9, Dumps.portable521x9_ok.1, c⟩,
    ⟨by decide +kernel, portable521x10, Dumps.portable521x10_ok.1, c⟩⟩

end NistP.Small.Aeneas.Ways
