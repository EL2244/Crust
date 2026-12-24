import NistP.Small.Aeneas.Ways.Way
import NistP.Small.Methods.OkIfma521
namespace NistP.Small.Aeneas.Ways
set_option Elab.async false

theorem ifma521x1 : Way (kit521 0 .Ifma521) params521 Dumps.ifma521x1 := by decide +kernel
theorem ifma521x2 : Way (kit521 0 .Ifma521) params521 Dumps.ifma521x2 := by decide +kernel
theorem ifma521x3 : Way (kit521 0 .Ifma521) params521 Dumps.ifma521x3 := by decide +kernel
theorem ifma521x4 : Way (kit521 0 .Ifma521) params521 Dumps.ifma521x4 := by decide +kernel
theorem ifma521x5 : Way (kit521 0 .Ifma521) params521 Dumps.ifma521x5 := by decide +kernel
theorem ifma521x6 : Way (kit521 0 .Ifma521) params521 Dumps.ifma521x6 := by decide +kernel
theorem ifma521x7 : Way (kit521 0 .Ifma521) params521 Dumps.ifma521x7 := by decide +kernel
theorem ifma521x8 : Way (kit521 0 .Ifma521) params521 Dumps.ifma521x8 := by decide +kernel
theorem ifma521x9 : Way (kit521 0 .Ifma521) params521 Dumps.ifma521x9 := by decide +kernel
theorem ifma521x10 : Way (kit521 0 .Ifma521) params521 Dumps.ifma521x10 := by decide +kernel
theorem ifma521 : ∀ x ∈ (ways521 .Ifma521).zipIdx, x.1.method = x.2 + 1 ∧ Passes (kit521 0 .Ifma521) params521 x.1 := by
  letI := exact P521
  have c {E} := combs_under (E := E) (by decide +kernel) Shadow.ifma521
  simp only [ways521, List.zipIdx_cons, List.zipIdx_nil, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨by decide +kernel, ifma521x1, Dumps.ifma521x1_ok.1, c⟩,
    ⟨by decide +kernel, ifma521x2, Dumps.ifma521x2_ok.1, c⟩,
    ⟨by decide +kernel, ifma521x3, Dumps.ifma521x3_ok.1, c⟩,
    ⟨by decide +kernel, ifma521x4, Dumps.ifma521x4_ok.1, c⟩,
    ⟨by decide +kernel, ifma521x5, Dumps.ifma521x5_ok.1, c⟩,
    ⟨by decide +kernel, ifma521x6, Dumps.ifma521x6_ok.1, c⟩,
    ⟨by decide +kernel, ifma521x7, Dumps.ifma521x7_ok.1, c⟩,
    ⟨by decide +kernel, ifma521x8, Dumps.ifma521x8_ok.1, c⟩,
    ⟨by decide +kernel, ifma521x9, Dumps.ifma521x9_ok.1, c⟩,
    ⟨by decide +kernel, ifma521x10, Dumps.ifma521x10_ok.1, c⟩⟩

end NistP.Small.Aeneas.Ways
