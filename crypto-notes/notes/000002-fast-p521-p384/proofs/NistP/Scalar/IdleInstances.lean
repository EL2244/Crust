import NistP.Scalar.IdleCheck
import NistP.Scalar.CombInstances

/-!
# Idle lanes: the schedule files

The files of `tools-schedule/schedules`: every `[k]G` of the designs and five `[k]P` of P-384.  The other multiplications have
theorems on windows and split scalars in place of a schedule.
-/
namespace NistP.Sched

private theorem p384_adx_base.planOk : Plan.ok p384_adx_base params384.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p384_adx_base_large.planOk : Plan.ok p384_adx_base_large params384.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p384_avx2_base.planOk : Plan.ok p384_avx2_base params384.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p384_avx2_mul.planOk : Plan.ok p384_avx2_mul params384.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p384_avx512f_base.planOk : Plan.ok p384_avx512f_base params384.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p384_avx512f_mul.planOk : Plan.ok p384_avx512f_mul params384.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p384_ifma128_base.planOk : Plan.ok p384_ifma128_base params384.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p384_ifma128_base_large.planOk : Plan.ok p384_ifma128_base_large params384.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p384_ifma128_base_x8.planOk : Plan.ok p384_ifma128_base_x8 params384.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p384_ifma256_base.planOk : Plan.ok p384_ifma256_base params384.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p384_ifma256_base_large.planOk : Plan.ok p384_ifma256_base_large params384.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p384_ifma256_base_x8.planOk : Plan.ok p384_ifma256_base_x8 params384.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p384_ifma256_mul.planOk : Plan.ok p384_ifma256_mul params384.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p384_ifma512_base.planOk : Plan.ok p384_ifma512_base params384.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p384_ifma512_base_x8.planOk : Plan.ok p384_ifma512_base_x8 params384.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p384_ifma512_mul.planOk : Plan.ok p384_ifma512_mul params384.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p384_ifma512_mul_x8.planOk : Plan.ok p384_ifma512_mul_x8 params384.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p384_portable_base.planOk : Plan.ok p384_portable_base params384.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p384_neon_base.planOk : Plan.ok p384_neon_base params384.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p384_ifma512_zen5_large.planOk : Plan.ok p384_ifma512_zen5_large params384.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel

/-- The schedule files for P-384. -/
def code384 : List Schedule :=
  [p384_adx_base, p384_adx_base_large, p384_avx2_base, p384_avx2_mul,
    p384_avx512f_base, p384_avx512f_mul, p384_ifma128_base,
    p384_ifma128_base_large, p384_ifma128_base_x8, p384_ifma256_base, p384_ifma256_base_large,
    p384_ifma256_base_x8, p384_ifma256_mul, p384_ifma512_base, p384_ifma512_base_x8, p384_ifma512_mul,
    p384_ifma512_mul_x8, p384_portable_base,
    p384_neon_base, p384_ifma512_zen5_large]

/-- STATUS: Each of the 20 schedule files for P-384 is well formed, lists no idle step, and can be run in levels over common
denominators, whatever harmless lanes stand idle beside the used ones: where the schedule is safe, the last denominator is nonzero
and the last pair of numbers stands for its result.  (These levels are an arrangement for the proof; the method runs its
chains in other coordinates.) -/
theorem code384_inLevels : ∀ S ∈ code384, S.wf = true ∧ S.tight = true ∧ ∃ used, InLevels P384 S used := by
  simp only [code384, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨p384_adx_base.spec.wf, by decide +kernel, _, Plan.inLevels p384_adx_base.spec.wf p384_adx_base.planOk⟩,
    ⟨p384_adx_base_large.spec.wf, by decide +kernel, _, Plan.inLevels p384_adx_base_large.spec.wf p384_adx_base_large.planOk⟩,
    ⟨p384_avx2_base.spec.wf, by decide +kernel, _, Plan.inLevels p384_avx2_base.spec.wf p384_avx2_base.planOk⟩,
    ⟨p384_avx2_mul.spec.wf, by decide +kernel, _, Plan.inLevels p384_avx2_mul.spec.wf p384_avx2_mul.planOk⟩,
    ⟨p384_avx512f_base.spec.wf, by decide +kernel, _, Plan.inLevels p384_avx512f_base.spec.wf p384_avx512f_base.planOk⟩,
    ⟨p384_avx512f_mul.spec.wf, by decide +kernel, _, Plan.inLevels p384_avx512f_mul.spec.wf p384_avx512f_mul.planOk⟩,
    ⟨p384_ifma128_base.spec.wf, by decide +kernel, _, Plan.inLevels p384_ifma128_base.spec.wf p384_ifma128_base.planOk⟩,
    ⟨p384_ifma128_base_large.spec.wf, by decide +kernel, _, Plan.inLevels p384_ifma128_base_large.spec.wf p384_ifma128_base_large.planOk⟩,
    ⟨p384_ifma128_base_x8.spec.wf, by decide +kernel, _, Plan.inLevels p384_ifma128_base_x8.spec.wf p384_ifma128_base_x8.planOk⟩,
    ⟨p384_ifma256_base.spec.wf, by decide +kernel, _, Plan.inLevels p384_ifma256_base.spec.wf p384_ifma256_base.planOk⟩,
    ⟨p384_ifma256_base_large.spec.wf, by decide +kernel, _, Plan.inLevels p384_ifma256_base_large.spec.wf p384_ifma256_base_large.planOk⟩,
    ⟨p384_ifma256_base_x8.spec.wf, by decide +kernel, _, Plan.inLevels p384_ifma256_base_x8.spec.wf p384_ifma256_base_x8.planOk⟩,
    ⟨p384_ifma256_mul.spec.wf, by decide +kernel, _, Plan.inLevels p384_ifma256_mul.spec.wf p384_ifma256_mul.planOk⟩,
    ⟨p384_ifma512_base.spec.wf, by decide +kernel, _, Plan.inLevels p384_ifma512_base.spec.wf p384_ifma512_base.planOk⟩,
    ⟨p384_ifma512_base_x8.spec.wf, by decide +kernel, _, Plan.inLevels p384_ifma512_base_x8.spec.wf p384_ifma512_base_x8.planOk⟩,
    ⟨p384_ifma512_mul.spec.wf, by decide +kernel, _, Plan.inLevels p384_ifma512_mul.spec.wf p384_ifma512_mul.planOk⟩,
    ⟨p384_ifma512_mul_x8.spec.wf, by decide +kernel, _, Plan.inLevels p384_ifma512_mul_x8.spec.wf p384_ifma512_mul_x8.planOk⟩,
    ⟨p384_portable_base.spec.wf, by decide +kernel, _, Plan.inLevels p384_portable_base.spec.wf p384_portable_base.planOk⟩,
    ⟨p384_neon_base.spec.wf, by decide +kernel, _, Plan.inLevels p384_neon_base.spec.wf p384_neon_base.planOk⟩,
    ⟨p384_ifma512_zen5_large.spec.wf, by decide +kernel, _, Plan.inLevels p384_ifma512_zen5_large.spec.wf p384_ifma512_zen5_large.planOk⟩⟩

private theorem p521_adx_base.planOk : Plan.ok p521_adx_base params521.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p521_adx_base_large.planOk : Plan.ok p521_adx_base_large params521.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p521_adx_base_x8.planOk : Plan.ok p521_adx_base_x8 params521.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p521_avx2_base.planOk : Plan.ok p521_avx2_base params521.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p521_avx2_base_large.planOk : Plan.ok p521_avx2_base_large params521.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p521_avx2_base_x8.planOk : Plan.ok p521_avx2_base_x8 params521.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p521_avx512f_base.planOk : Plan.ok p521_avx512f_base params521.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p521_ifma128_base.planOk : Plan.ok p521_ifma128_base params521.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p521_ifma128_base_large.planOk : Plan.ok p521_ifma128_base_large params521.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p521_ifma128_base_x8.planOk : Plan.ok p521_ifma128_base_x8 params521.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p521_ifma256_base.planOk : Plan.ok p521_ifma256_base params521.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p521_ifma256_base_large.planOk : Plan.ok p521_ifma256_base_large params521.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p521_ifma256_base_x8.planOk : Plan.ok p521_ifma256_base_x8 params521.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p521_ifma512_base.planOk : Plan.ok p521_ifma512_base params521.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p521_ifma512_base_large.planOk : Plan.ok p521_ifma512_base_large params521.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p521_ifma512_base_x8.planOk : Plan.ok p521_ifma512_base_x8 params521.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p521_portable_base.planOk : Plan.ok p521_portable_base params521.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p521_ifma256_base_gnr_large.planOk : Plan.ok p521_ifma256_base_gnr_large params521.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel
private theorem p521_ifma512_base_zen5_large.planOk : Plan.ok p521_ifma512_base_zen5_large params521.n [] (fun S => Plan.beside S.plan []) = true := by
  decide +kernel

/-- The schedule files for P-521. -/
def code521 : List Schedule :=
  [p521_adx_base, p521_adx_base_large, p521_adx_base_x8, p521_avx2_base, p521_avx2_base_large,
    p521_avx2_base_x8, p521_avx512f_base, p521_ifma128_base,
    p521_ifma128_base_large, p521_ifma128_base_x8, p521_ifma256_base, p521_ifma256_base_large,
    p521_ifma256_base_x8, p521_ifma512_base, p521_ifma512_base_large, p521_ifma512_base_x8, p521_portable_base,
    p521_ifma256_base_gnr_large, p521_ifma512_base_zen5_large]

/-- STATUS: Each of the 19 schedule files for P-521 is well formed, lists no idle step, and can be run in levels over common
denominators, whatever harmless lanes stand idle beside the used ones: where the schedule is safe, the last denominator is nonzero
and the last pair of numbers stands for its result.  (These levels are an arrangement for the proof; the method runs its
chains in other coordinates.) -/
theorem code521_inLevels : ∀ S ∈ code521, S.wf = true ∧ S.tight = true ∧ ∃ used, InLevels P521 S used := by
  simp only [code521, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨p521_adx_base.spec.wf, by decide +kernel, _, Plan.inLevels p521_adx_base.spec.wf p521_adx_base.planOk⟩,
    ⟨p521_adx_base_large.spec.wf, by decide +kernel, _, Plan.inLevels p521_adx_base_large.spec.wf p521_adx_base_large.planOk⟩,
    ⟨p521_adx_base_x8.spec.wf, by decide +kernel, _, Plan.inLevels p521_adx_base_x8.spec.wf p521_adx_base_x8.planOk⟩,
    ⟨p521_avx2_base.spec.wf, by decide +kernel, _, Plan.inLevels p521_avx2_base.spec.wf p521_avx2_base.planOk⟩,
    ⟨p521_avx2_base_large.spec.wf, by decide +kernel, _, Plan.inLevels p521_avx2_base_large.spec.wf p521_avx2_base_large.planOk⟩,
    ⟨p521_avx2_base_x8.spec.wf, by decide +kernel, _, Plan.inLevels p521_avx2_base_x8.spec.wf p521_avx2_base_x8.planOk⟩,
    ⟨p521_avx512f_base.spec.wf, by decide +kernel, _, Plan.inLevels p521_avx512f_base.spec.wf p521_avx512f_base.planOk⟩,
    ⟨p521_ifma128_base.spec.wf, by decide +kernel, _, Plan.inLevels p521_ifma128_base.spec.wf p521_ifma128_base.planOk⟩,
    ⟨p521_ifma128_base_large.spec.wf, by decide +kernel, _, Plan.inLevels p521_ifma128_base_large.spec.wf p521_ifma128_base_large.planOk⟩,
    ⟨p521_ifma128_base_x8.spec.wf, by decide +kernel, _, Plan.inLevels p521_ifma128_base_x8.spec.wf p521_ifma128_base_x8.planOk⟩,
    ⟨p521_ifma256_base.spec.wf, by decide +kernel, _, Plan.inLevels p521_ifma256_base.spec.wf p521_ifma256_base.planOk⟩,
    ⟨p521_ifma256_base_large.spec.wf, by decide +kernel, _, Plan.inLevels p521_ifma256_base_large.spec.wf p521_ifma256_base_large.planOk⟩,
    ⟨p521_ifma256_base_x8.spec.wf, by decide +kernel, _, Plan.inLevels p521_ifma256_base_x8.spec.wf p521_ifma256_base_x8.planOk⟩,
    ⟨p521_ifma512_base.spec.wf, by decide +kernel, _, Plan.inLevels p521_ifma512_base.spec.wf p521_ifma512_base.planOk⟩,
    ⟨p521_ifma512_base_large.spec.wf, by decide +kernel, _, Plan.inLevels p521_ifma512_base_large.spec.wf p521_ifma512_base_large.planOk⟩,
    ⟨p521_ifma512_base_x8.spec.wf, by decide +kernel, _, Plan.inLevels p521_ifma512_base_x8.spec.wf p521_ifma512_base_x8.planOk⟩,
    ⟨p521_portable_base.spec.wf, by decide +kernel, _, Plan.inLevels p521_portable_base.spec.wf p521_portable_base.planOk⟩,
    ⟨p521_ifma256_base_gnr_large.spec.wf, by decide +kernel, _, Plan.inLevels p521_ifma256_base_gnr_large.spec.wf p521_ifma256_base_gnr_large.planOk⟩,
    ⟨p521_ifma512_base_zen5_large.spec.wf, by decide +kernel, _, Plan.inLevels p521_ifma512_base_zen5_large.spec.wf p521_ifma512_base_zen5_large.planOk⟩⟩

end NistP.Sched
