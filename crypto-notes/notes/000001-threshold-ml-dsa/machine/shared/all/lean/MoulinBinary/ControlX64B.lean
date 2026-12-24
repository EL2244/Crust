import MoulinBinary.ControlX64
/-! Binaries for x86-64 that leave the secret behind, that fault, or that have no flaw. -/
namespace Threshold.Processor.Control.X

theorem left_differ : ∀ b ∈ left, Leaves Machine.x64 b 0 := fun b h =>
  leaves x64_eq ((by decide +kernel : ∀ b ∈ left, trial Machine.x64 b 0 x64 = some (false, false)) b h)
theorem stuck_fault : ∀ b ∈ stuck, Stuck Machine.x64 b := fun b h =>
  faults x64_eq ((by decide +kernel : ∀ b ∈ stuck, (quick Machine.x64 b 0 x64 0).any ((5, []) ∈ flat ·) = true) b h)
/-- Without a flaw: no operation, a conditional move. -/
theorem clean0 : Passes Machine.x64 (code []) 0 := passes x64_eq (by decide +kernel)
theorem clean1 : Passes Machine.x64 (code (test ++ [0x48, 0x0F, 0x44, 0xC1])) 0 := passes x64_eq (by decide +kernel)

end Threshold.Processor.Control.X
