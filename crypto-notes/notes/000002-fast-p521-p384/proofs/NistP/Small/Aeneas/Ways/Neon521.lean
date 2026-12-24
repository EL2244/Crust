import NistP.Small.Aeneas.Ways.Way
import NistP.Small.Methods.OkNeon521
namespace NistP.Small.Aeneas.Ways
set_option Elab.async false

theorem neon521x1 : Way (kit521 0 .Neon521) params521 Dumps.neon521x1 := by decide +kernel
theorem neon521x2 : Way (kit521 0 .Neon521) params521 Dumps.neon521x2 := by decide +kernel
theorem neon521x3 : Way (kit521 0 .Neon521) params521 Dumps.neon521x3 := by decide +kernel
theorem neon521x4 : Way (kit521 0 .Neon521) params521 Dumps.neon521x4 := by decide +kernel
theorem neon521x5 : Way (kit521 0 .Neon521) params521 Dumps.neon521x5 := by decide +kernel
theorem neon521x6 : Way (kit521 0 .Neon521) params521 Dumps.neon521x6 := by decide +kernel
theorem neon521x7 : Way (kit521 0 .Neon521) params521 Dumps.neon521x7 := by decide +kernel
theorem neon521x8 : Way (kit521 0 .Neon521) params521 Dumps.neon521x8 := by decide +kernel
theorem neon521x9 : Way (kit521 0 .Neon521) params521 Dumps.neon521x9 := by decide +kernel
theorem neon521x10 : Way (kit521 0 .Neon521) params521 Dumps.neon521x10 := by decide +kernel
theorem neon521 : ∀ x ∈ (ways521 .Neon521).zipIdx, x.1.method = x.2 + 1 ∧ Passes (kit521 0 .Neon521) params521 x.1 := by
  letI := exact P521
  have c {E} := combs_under (E := E) (by decide +kernel) Shadow.neon521
  simp only [ways521, List.zipIdx_cons, List.zipIdx_nil, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨by decide +kernel, neon521x1, Dumps.neon521x1_ok.1, c⟩,
    ⟨by decide +kernel, neon521x2, Dumps.neon521x2_ok.1, c⟩,
    ⟨by decide +kernel, neon521x3, Dumps.neon521x3_ok.1, c⟩,
    ⟨by decide +kernel, neon521x4, Dumps.neon521x4_ok.1, c⟩,
    ⟨by decide +kernel, neon521x5, Dumps.neon521x5_ok.1, c⟩,
    ⟨by decide +kernel, neon521x6, Dumps.neon521x6_ok.1, c⟩,
    ⟨by decide +kernel, neon521x7, Dumps.neon521x7_ok.1, c⟩,
    ⟨by decide +kernel, neon521x8, Dumps.neon521x8_ok.1, c⟩,
    ⟨by decide +kernel, neon521x9, Dumps.neon521x9_ok.1, c⟩,
    ⟨by decide +kernel, neon521x10, Dumps.neon521x10_ok.1, c⟩⟩

end NistP.Small.Aeneas.Ways
