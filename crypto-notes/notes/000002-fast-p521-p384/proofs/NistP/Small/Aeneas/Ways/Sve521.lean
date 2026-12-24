import NistP.Small.Aeneas.Ways.Way
import NistP.Small.Methods.OkSve521
namespace NistP.Small.Aeneas.Ways
set_option Elab.async false

theorem sve521x1 : Way (kit521 0 .Sve521) params521 Dumps.sve521x1 := by decide +kernel
theorem sve521x2 : Way (kit521 0 .Sve521) params521 Dumps.sve521x2 := by decide +kernel
theorem sve521x3 : Way (kit521 0 .Sve521) params521 Dumps.sve521x3 := by decide +kernel
theorem sve521x4 : Way (kit521 0 .Sve521) params521 Dumps.sve521x4 := by decide +kernel
theorem sve521x5 : Way (kit521 0 .Sve521) params521 Dumps.sve521x5 := by decide +kernel
theorem sve521x6 : Way (kit521 0 .Sve521) params521 Dumps.sve521x6 := by decide +kernel
theorem sve521x7 : Way (kit521 0 .Sve521) params521 Dumps.sve521x7 := by decide +kernel
theorem sve521x8 : Way (kit521 0 .Sve521) params521 Dumps.sve521x8 := by decide +kernel
theorem sve521x9 : Way (kit521 0 .Sve521) params521 Dumps.sve521x9 := by decide +kernel
theorem sve521x10 : Way (kit521 0 .Sve521) params521 Dumps.sve521x10 := by decide +kernel
theorem sve521 : ∀ x ∈ (ways521 .Sve521).zipIdx, x.1.method = x.2 + 1 ∧ Passes (kit521 0 .Sve521) params521 x.1 := by
  letI := exact P521
  have c {E} := combs_under (E := E) (by decide +kernel) Shadow.sve521
  simp only [ways521, List.zipIdx_cons, List.zipIdx_nil, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨by decide +kernel, sve521x1, Dumps.sve521x1_ok.1, c⟩,
    ⟨by decide +kernel, sve521x2, Dumps.sve521x2_ok.1, c⟩,
    ⟨by decide +kernel, sve521x3, Dumps.sve521x3_ok.1, c⟩,
    ⟨by decide +kernel, sve521x4, Dumps.sve521x4_ok.1, c⟩,
    ⟨by decide +kernel, sve521x5, Dumps.sve521x5_ok.1, c⟩,
    ⟨by decide +kernel, sve521x6, Dumps.sve521x6_ok.1, c⟩,
    ⟨by decide +kernel, sve521x7, Dumps.sve521x7_ok.1, c⟩,
    ⟨by decide +kernel, sve521x8, Dumps.sve521x8_ok.1, c⟩,
    ⟨by decide +kernel, sve521x9, Dumps.sve521x9_ok.1, c⟩,
    ⟨by decide +kernel, sve521x10, Dumps.sve521x10_ok.1, c⟩⟩

end NistP.Small.Aeneas.Ways
