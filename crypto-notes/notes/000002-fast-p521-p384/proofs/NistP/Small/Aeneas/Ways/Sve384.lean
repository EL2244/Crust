import NistP.Small.Aeneas.Ways.Way
import NistP.Small.Methods.OkSve384
namespace NistP.Small.Aeneas.Ways
set_option Elab.async false

theorem sve384x1 : Way (kit384 0 .Sve384) params384 Dumps.sve384x1 := by decide +kernel
theorem sve384x2 : Way (kit384 0 .Sve384) params384 Dumps.sve384x2 := by decide +kernel
theorem sve384x3 : Way (kit384 0 .Sve384) params384 Dumps.sve384x3 := by decide +kernel
theorem sve384x4 : Way (kit384 0 .Sve384) params384 Dumps.sve384x4 := by decide +kernel
theorem sve384x5 : Way (kit384 0 .Sve384) params384 Dumps.sve384x5 := by decide +kernel
theorem sve384x6 : Way (kit384 0 .Sve384) params384 Dumps.sve384x6 := by decide +kernel
theorem sve384x7 : Way (kit384 0 .Sve384) params384 Dumps.sve384x7 := by decide +kernel
theorem sve384x8 : Way (kit384 0 .Sve384) params384 Dumps.sve384x8 := by decide +kernel
theorem sve384x9 : Way (kit384 0 .Sve384) params384 Dumps.sve384x9 := by decide +kernel
theorem sve384x10 : Way (kit384 0 .Sve384) params384 Dumps.sve384x10 := by decide +kernel
theorem sve384 : ∀ x ∈ (ways384 .Sve384).zipIdx, x.1.method = x.2 + 1 ∧ Passes (kit384 0 .Sve384) params384 x.1 := by
  letI := exact P384
  have c {E} := combs_under (E := E) (by decide +kernel) Shadow.sve384
  simp only [ways384, List.zipIdx_cons, List.zipIdx_nil, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨by decide +kernel, sve384x1, Dumps.sve384x1_ok.1, c⟩,
    ⟨by decide +kernel, sve384x2, Dumps.sve384x2_ok.1, c⟩,
    ⟨by decide +kernel, sve384x3, Dumps.sve384x3_ok.1, c⟩,
    ⟨by decide +kernel, sve384x4, Dumps.sve384x4_ok.1, c⟩,
    ⟨by decide +kernel, sve384x5, Dumps.sve384x5_ok.1, c⟩,
    ⟨by decide +kernel, sve384x6, Dumps.sve384x6_ok.1, c⟩,
    ⟨by decide +kernel, sve384x7, Dumps.sve384x7_ok.1, c⟩,
    ⟨by decide +kernel, sve384x8, Dumps.sve384x8_ok.1, c⟩,
    ⟨by decide +kernel, sve384x9, Dumps.sve384x9_ok.1, c⟩,
    ⟨by decide +kernel, sve384x10, Dumps.sve384x10_ok.1, c⟩⟩

end NistP.Small.Aeneas.Ways
