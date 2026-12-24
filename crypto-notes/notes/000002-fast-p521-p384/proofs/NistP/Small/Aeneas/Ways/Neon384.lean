import NistP.Small.Aeneas.Ways.Way
import NistP.Small.Methods.OkNeon384
namespace NistP.Small.Aeneas.Ways
set_option Elab.async false

theorem neon384x1 : Way (kit384 0 .Neon384) params384 Dumps.neon384x1 := by decide +kernel
theorem neon384x2 : Way (kit384 0 .Neon384) params384 Dumps.neon384x2 := by decide +kernel
theorem neon384x3 : Way (kit384 0 .Neon384) params384 Dumps.neon384x3 := by decide +kernel
theorem neon384x4 : Way (kit384 0 .Neon384) params384 Dumps.neon384x4 := by decide +kernel
theorem neon384x5 : Way (kit384 0 .Neon384) params384 Dumps.neon384x5 := by decide +kernel
theorem neon384x6 : Way (kit384 0 .Neon384) params384 Dumps.neon384x6 := by decide +kernel
theorem neon384x7 : Way (kit384 0 .Neon384) params384 Dumps.neon384x7 := by decide +kernel
theorem neon384x8 : Way (kit384 0 .Neon384) params384 Dumps.neon384x8 := by decide +kernel
theorem neon384x9 : Way (kit384 0 .Neon384) params384 Dumps.neon384x9 := by decide +kernel
theorem neon384x10 : Way (kit384 0 .Neon384) params384 Dumps.neon384x10 := by decide +kernel
theorem neon384 : ∀ x ∈ (ways384 .Neon384).zipIdx, x.1.method = x.2 + 1 ∧ Passes (kit384 0 .Neon384) params384 x.1 := by
  letI := exact P384
  have c {E} := combs_under (E := E) (by decide +kernel) Shadow.neon384
  simp only [ways384, List.zipIdx_cons, List.zipIdx_nil, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨by decide +kernel, neon384x1, Dumps.neon384x1_ok.1, c⟩,
    ⟨by decide +kernel, neon384x2, Dumps.neon384x2_ok.1, c⟩,
    ⟨by decide +kernel, neon384x3, Dumps.neon384x3_ok.1, c⟩,
    ⟨by decide +kernel, neon384x4, Dumps.neon384x4_ok.1, c⟩,
    ⟨by decide +kernel, neon384x5, Dumps.neon384x5_ok.1, c⟩,
    ⟨by decide +kernel, neon384x6, Dumps.neon384x6_ok.1, c⟩,
    ⟨by decide +kernel, neon384x7, Dumps.neon384x7_ok.1, c⟩,
    ⟨by decide +kernel, neon384x8, Dumps.neon384x8_ok.1, c⟩,
    ⟨by decide +kernel, neon384x9, Dumps.neon384x9_ok.1, c⟩,
    ⟨by decide +kernel, neon384x10, Dumps.neon384x10_ok.1, c⟩⟩

end NistP.Small.Aeneas.Ways
