import Transfer.X86.CallsBase
import Transfer.Claims.SampleX86
/-! # The premises of Calls* can hold -/
noncomputable section
namespace SailX86.Small
open NistP Isa Isa.Core Isa.X86 NistP.Small NistP.Small.X86 Compose Compose.X86
set_option maxRecDepth 1000000

/-! ## Statements (trusted) -/

/-- In the link of images.py, on a processor with all features -/
def Meets (g : Small.Call) : Prop := CallMet (Ready (object.link linked) 0 every) (Away (object.link linked) 0) (sym linked 0) machine sysV g

/-! ## Proofs -/

theorem example_fits : Fits linked 0 := ⟨resolved, by decide⟩
theorem met {l : List NistP.Small.Run} {F} (h : ∀ r ∈ l, tried spots F r = true) : ∀ r ∈ l, Meets (call machine F r) := fun r m =>
  call_met (admits (checked.short _).1) (h r m) (spotted (by decide +kernel))
theorem away : Away (object.link linked) 0 (2 ^ 21) := away_of (checked.short _).1

end SailX86.Small
