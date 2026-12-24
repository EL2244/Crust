import MoulinBinary.ControlX64
/-! Binaries for x86-64 whose time depends on the secret. -/
namespace Threshold.Processor.Control.X

theorem timed_differ : ∀ b ∈ timed, Times Machine.x64 b 0 := fun b h =>
  times x64_eq ((by decide +kernel : ∀ b ∈ timed, trial Machine.x64 b 0 x64 = some (true, false)) b h)

end Threshold.Processor.Control.X
