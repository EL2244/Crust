import NistP.Small.Aeneas.Ways.Way
import NistP.Small.Methods.OkAvx2384
namespace NistP.Small.Aeneas.Ways
set_option Elab.async false

theorem avx2384x1 : Way (kit384 0 .Avx2384) params384 Dumps.avx2384x1 := by decide +kernel
theorem avx2384x2 : Way (kit384 0 .Avx2384) params384 Dumps.avx2384x2 := by decide +kernel
theorem avx2384x3 : Way (kit384 0 .Avx2384) params384 Dumps.avx2384x3 := by decide +kernel
theorem avx2384x4 : Way (kit384 0 .Avx2384) params384 Dumps.avx2384x4 := by decide +kernel
theorem avx2384x5 : Way (kit384 0 .Avx2384) params384 Dumps.avx2384x5 := by decide +kernel
theorem avx2384x6 : Way (kit384 0 .Avx2384) params384 Dumps.avx2384x6 := by decide +kernel
theorem avx2384x7 : Way (kit384 0 .Avx2384) params384 Dumps.avx2384x7 := by decide +kernel
theorem avx2384x8 : Way (kit384 0 .Avx2384) params384 Dumps.avx2384x8 := by decide +kernel
theorem avx2384x9 : Way (kit384 0 .Avx2384) params384 Dumps.avx2384x9 := by decide +kernel
theorem avx2384x10 : Way (kit384 0 .Avx2384) params384 Dumps.avx2384x10 := by decide +kernel
theorem avx2384 : ∀ x ∈ (ways384 .Avx2384).zipIdx, x.1.method = x.2 + 1 ∧ Passes (kit384 0 .Avx2384) params384 x.1 := by
  letI := exact P384
  have c {E} := combs_under (E := E) (by decide +kernel) Shadow.avx2384
  simp only [ways384, List.zipIdx_cons, List.zipIdx_nil, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨by decide +kernel, avx2384x1, Dumps.avx2384x1_ok.1, c⟩,
    ⟨by decide +kernel, avx2384x2, Dumps.avx2384x2_ok.1, c⟩,
    ⟨by decide +kernel, avx2384x3, Dumps.avx2384x3_ok.1, c⟩,
    ⟨by decide +kernel, avx2384x4, Dumps.avx2384x4_ok.1, c⟩,
    ⟨by decide +kernel, avx2384x5, Dumps.avx2384x5_ok.1, c⟩,
    ⟨by decide +kernel, avx2384x6, Dumps.avx2384x6_ok.1, c⟩,
    ⟨by decide +kernel, avx2384x7, Dumps.avx2384x7_ok.1, c⟩,
    ⟨by decide +kernel, avx2384x8, Dumps.avx2384x8_ok.1, c⟩,
    ⟨by decide +kernel, avx2384x9, Dumps.avx2384x9_ok.1, c⟩,
    ⟨by decide +kernel, avx2384x10, Dumps.avx2384x10_ok.1, c⟩⟩

end NistP.Small.Aeneas.Ways
