import NistP.Small.Aeneas.Ways.Way
import NistP.Small.Methods.OkWords384
namespace NistP.Small.Aeneas.Ways
set_option Elab.async false

theorem words384x1 : Way (kit384 0 .Words384) params384 Dumps.words384x1 := by decide +kernel
theorem words384x2 : Way (kit384 0 .Words384) params384 Dumps.words384x2 := by decide +kernel
theorem words384x3 : Way (kit384 0 .Words384) params384 Dumps.words384x3 := by decide +kernel
theorem words384x4 : Way (kit384 0 .Words384) params384 Dumps.words384x4 := by decide +kernel
theorem words384x5 : Way (kit384 0 .Words384) params384 Dumps.words384x5 := by decide +kernel
theorem words384x6 : Way (kit384 0 .Words384) params384 Dumps.words384x6 := by decide +kernel
theorem words384x7 : Way (kit384 0 .Words384) params384 Dumps.words384x7 := by decide +kernel
theorem words384x8 : Way (kit384 0 .Words384) params384 Dumps.words384x8 := by decide +kernel
theorem words384x9 : Way (kit384 0 .Words384) params384 Dumps.words384x9 := by decide +kernel
theorem words384x10 : Way (kit384 0 .Words384) params384 Dumps.words384x10 := by decide +kernel
theorem words384 : ∀ x ∈ (ways384 .Words384).zipIdx, x.1.method = x.2 + 1 ∧ Passes (kit384 0 .Words384) params384 x.1 := by
  letI := exact P384
  have c {E} := combs_under (E := E) (by decide +kernel) Shadow.words384
  simp only [ways384, List.zipIdx_cons, List.zipIdx_nil, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨by decide +kernel, words384x1, Dumps.words384x1_ok.1, c⟩,
    ⟨by decide +kernel, words384x2, Dumps.words384x2_ok.1, c⟩,
    ⟨by decide +kernel, words384x3, Dumps.words384x3_ok.1, c⟩,
    ⟨by decide +kernel, words384x4, Dumps.words384x4_ok.1, c⟩,
    ⟨by decide +kernel, words384x5, Dumps.words384x5_ok.1, c⟩,
    ⟨by decide +kernel, words384x6, Dumps.words384x6_ok.1, c⟩,
    ⟨by decide +kernel, words384x7, Dumps.words384x7_ok.1, c⟩,
    ⟨by decide +kernel, words384x8, Dumps.words384x8_ok.1, c⟩,
    ⟨by decide +kernel, words384x9, Dumps.words384x9_ok.1, c⟩,
    ⟨by decide +kernel, words384x10, Dumps.words384x10_ok.1, c⟩⟩

end NistP.Small.Aeneas.Ways
