import NistP.Small.Aeneas.Ways.Way
import NistP.Small.Methods.OkAvx2521
namespace NistP.Small.Aeneas.Ways
set_option Elab.async false

theorem avx2521x1 : Way (kit521 0 .Avx2521) params521 Dumps.avx2521x1 := by decide +kernel
theorem avx2521x2 : Way (kit521 0 .Avx2521) params521 Dumps.avx2521x2 := by decide +kernel
theorem avx2521x3 : Way (kit521 0 .Avx2521) params521 Dumps.avx2521x3 := by decide +kernel
theorem avx2521x4 : Way (kit521 0 .Avx2521) params521 Dumps.avx2521x4 := by decide +kernel
theorem avx2521x5 : Way (kit521 0 .Avx2521) params521 Dumps.avx2521x5 := by decide +kernel
theorem avx2521x6 : Way (kit521 0 .Avx2521) params521 Dumps.avx2521x6 := by decide +kernel
theorem avx2521x7 : Way (kit521 0 .Avx2521) params521 Dumps.avx2521x7 := by decide +kernel
theorem avx2521x8 : Way (kit521 0 .Avx2521) params521 Dumps.avx2521x8 := by decide +kernel
theorem avx2521x9 : Way (kit521 0 .Avx2521) params521 Dumps.avx2521x9 := by decide +kernel
theorem avx2521x10 : Way (kit521 0 .Avx2521) params521 Dumps.avx2521x10 := by decide +kernel
theorem avx2521 : ∀ x ∈ (ways521 .Avx2521).zipIdx, x.1.method = x.2 + 1 ∧ Passes (kit521 0 .Avx2521) params521 x.1 := by
  letI := exact P521
  have c {E} := combs_under (E := E) (by decide +kernel) Shadow.avx2521
  simp only [ways521, List.zipIdx_cons, List.zipIdx_nil, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨by decide +kernel, avx2521x1, Dumps.avx2521x1_ok.1, c⟩,
    ⟨by decide +kernel, avx2521x2, Dumps.avx2521x2_ok.1, c⟩,
    ⟨by decide +kernel, avx2521x3, Dumps.avx2521x3_ok.1, c⟩,
    ⟨by decide +kernel, avx2521x4, Dumps.avx2521x4_ok.1, c⟩,
    ⟨by decide +kernel, avx2521x5, Dumps.avx2521x5_ok.1, c⟩,
    ⟨by decide +kernel, avx2521x6, Dumps.avx2521x6_ok.1, c⟩,
    ⟨by decide +kernel, avx2521x7, Dumps.avx2521x7_ok.1, c⟩,
    ⟨by decide +kernel, avx2521x8, Dumps.avx2521x8_ok.1, c⟩,
    ⟨by decide +kernel, avx2521x9, Dumps.avx2521x9_ok.1, c⟩,
    ⟨by decide +kernel, avx2521x10, Dumps.avx2521x10_ok.1, c⟩⟩

end NistP.Small.Aeneas.Ways
