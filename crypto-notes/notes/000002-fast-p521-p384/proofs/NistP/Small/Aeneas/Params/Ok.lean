import NistP.Small.Aeneas.Dumps
import NistP.Small.Main
import NistP.Spec.P384
import NistP.Spec.P521
import NistP.Kernel.For.Small
/-! # The dumps hold the constants of their curves -/
set_option Elab.async false
namespace NistP.Small.Aeneas.Param

theorem ifma384_fine : Lit.ifma384.Fine P384 (2 ^ 384) := by kernel_decide
theorem ifma128384_fine : Lit.ifma128384.Fine P384 (2 ^ 384) := by kernel_decide
theorem avx2384_fine : Lit.avx2384.Fine P384 (2 ^ 384) := by kernel_decide
theorem mulx384_fine : Lit.mulx384.Fine P384 (2 ^ 384) := by kernel_decide
theorem sve384_fine : Lit.sve384.Fine P384 (2 ^ 384) := by kernel_decide
theorem words384_fine : Lit.words384.Fine P384 (2 ^ 384) := by kernel_decide
theorem neon384_fine : Lit.neon384.Fine P384 (2 ^ 384) := by kernel_decide
theorem portable384_fine : Lit.portable384.Fine P384 (2 ^ 384) := by kernel_decide
theorem ifma521_fine : Lit.ifma521.Fine P521 (2 ^ 576) := by kernel_decide
theorem ifma128521_fine : Lit.ifma128521.Fine P521 (2 ^ 576) := by kernel_decide
theorem avx2521_fine : Lit.avx2521.Fine P521 (2 ^ 576) := by kernel_decide
theorem mulx521_fine : Lit.mulx521.Fine P521 (2 ^ 576) := by kernel_decide
theorem sve521_fine : Lit.sve521.Fine P521 (2 ^ 576) := by kernel_decide
theorem neon521_fine : Lit.neon521.Fine P521 (2 ^ 576) := by kernel_decide
theorem portable521_fine : Lit.portable521.Fine P521 (2 ^ 576) := by kernel_decide

end NistP.Small.Aeneas.Param
