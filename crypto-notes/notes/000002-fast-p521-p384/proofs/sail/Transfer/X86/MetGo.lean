import Transfer.X86.LinkGoIfma
import Transfer.X86.LinkGoAvx
import Transfer.X86.Ends
import Transfer.GoMet
import NistP.GoSmall.Check.DivideCalls
import NistP.GoSmall.Check.Divide30Calls
/-! # The premises of UnitsGo can hold -/
noncomputable section
namespace SailX86
open NistP Isa Isa.Core Isa.X86 NistP.GoSmall NistP.GoSmall.Asm NistP.GoSmall.Trace Compose
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace GoIfma
theorem ready : ∃ code, Admits (Ready (object.link linked) 0 [.avx512, .ifma, .vbmi2, .bmi]) (2 ^ 20) code flags := ⟨_, admits (checked.short _).1⟩
theorem away : Away (object.link linked) 0 (2 ^ 21) := away_of (checked.short _).1
theorem units_met (A : Asm.Abi) (a : A.a64 = false) (b : A.below ≤ 1024) : ∀ size ≤ 2 ^ 15, UnitMet (Ready (object.link linked) 0 [.avx512, .ifma, .vbmi2, .bmi]) (Away (object.link linked) 0) (places (object.link linked) 0) ifma A size := fun _ s =>
  unit_met (dat := spots) ready.choose_spec (by decide +kernel) (spotted (by decide +kernel)) away b s (by simp only [Asm.Abi.sp, a]; decide) fun _ => a
theorem contracts_met : ∀ c ∈ drainCall ifma.data.length 0 :: [0, 1, 2].map (zeroCall ifma.data.length 0) ++ [0, 2 ^ 47].map (updateCall ifma.data.length 0 0x1f80) ++ [22, 29].flatMap fun N => [false, true].map (divideCall ifma.data.length 0 0x1f80 N),
    ∀ e, Met (Ready (object.link linked) 0 [.avx512, .ifma, .vbmi2, .bmi]) (Away (object.link linked) 0) (places (object.link linked) 0) ifma { c with entry := e } (2 ^ 20) := met_all (dat := spots) ready.choose_spec (spotted (by decide +kernel)) (by decide +kernel)
end GoIfma
namespace GoAvx
theorem ready : ∃ code, Admits (Ready (object.link linked) 0 [.bmi]) (2 ^ 20) code flags := ⟨_, admits (checked.short _).1⟩
theorem away : Away (object.link linked) 0 (2 ^ 21) := away_of (checked.short _).1
theorem units_met (A : Asm.Abi) (a : A.a64 = false) (b : A.below ≤ 1024) : ∀ size ≤ 2 ^ 15, UnitMet (Ready (object.link linked) 0 [.bmi]) (Away (object.link linked) 0) (places (object.link linked) 0) avx2 A size := fun _ s =>
  unit_met (dat := spots) ready.choose_spec (by decide +kernel) (spotted (by decide +kernel)) away b s (by simp only [Asm.Abi.sp, a]; decide) fun _ => a
theorem contracts_met : ∀ c ∈ [0, 2 ^ 29].map (update30Call avx2.data.length 0 0x1f80) ++ [43, 58].flatMap fun N => [false, true].map (divide30Call avx2.data.length 0 0x1f80 N),
    ∀ e, Met (Ready (object.link linked) 0 [.bmi]) (Away (object.link linked) 0) (places (object.link linked) 0) avx2 { c with entry := e } (2 ^ 20) := met_all (dat := spots) ready.choose_spec (spotted (by decide +kernel)) (by decide +kernel)
end GoAvx

end SailX86
