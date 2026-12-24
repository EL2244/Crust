import NistP.Small.Aeneas.Ways.Way
import NistP.Small.Methods.OkMulx384
namespace NistP.Small.Aeneas.Ways
set_option Elab.async false

theorem mulx384x1 : Way (kit384 0 .Mulx384) params384 Dumps.mulx384x1 := by decide +kernel
theorem mulx384x2 : Way (kit384 0 .Mulx384) params384 Dumps.mulx384x2 := by decide +kernel
theorem mulx384x3 : Way (kit384 0 .Mulx384) params384 Dumps.mulx384x3 := by decide +kernel
theorem mulx384x4 : Way (kit384 0 .Mulx384) params384 Dumps.mulx384x4 := by decide +kernel
theorem mulx384x5 : Way (kit384 0 .Mulx384) params384 Dumps.mulx384x5 := by decide +kernel
theorem mulx384x6 : Way (kit384 0 .Mulx384) params384 Dumps.mulx384x6 := by decide +kernel
theorem mulx384x7 : Way (kit384 0 .Mulx384) params384 Dumps.mulx384x7 := by decide +kernel
theorem mulx384x8 : Way (kit384 0 .Mulx384) params384 Dumps.mulx384x8 := by decide +kernel
theorem mulx384x9 : Way (kit384 0 .Mulx384) params384 Dumps.mulx384x9 := by decide +kernel
theorem mulx384x10 : Way (kit384 0 .Mulx384) params384 Dumps.mulx384x10 := by decide +kernel
theorem mulx384 : ∀ x ∈ (ways384 .Mulx384).zipIdx, x.1.method = x.2 + 1 ∧ Passes (kit384 0 .Mulx384) params384 x.1 := by
  letI := exact P384
  have c {E} := combs_under (E := E) (by decide +kernel) Shadow.mulx384
  simp only [ways384, List.zipIdx_cons, List.zipIdx_nil, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨by decide +kernel, mulx384x1, Dumps.mulx384x1_ok.1, c⟩,
    ⟨by decide +kernel, mulx384x2, Dumps.mulx384x2_ok.1, c⟩,
    ⟨by decide +kernel, mulx384x3, Dumps.mulx384x3_ok.1, c⟩,
    ⟨by decide +kernel, mulx384x4, Dumps.mulx384x4_ok.1, c⟩,
    ⟨by decide +kernel, mulx384x5, Dumps.mulx384x5_ok.1, c⟩,
    ⟨by decide +kernel, mulx384x6, Dumps.mulx384x6_ok.1, c⟩,
    ⟨by decide +kernel, mulx384x7, Dumps.mulx384x7_ok.1, c⟩,
    ⟨by decide +kernel, mulx384x8, Dumps.mulx384x8_ok.1, c⟩,
    ⟨by decide +kernel, mulx384x9, Dumps.mulx384x9_ok.1, c⟩,
    ⟨by decide +kernel, mulx384x10, Dumps.mulx384x10_ok.1, c⟩⟩

end NistP.Small.Aeneas.Ways
