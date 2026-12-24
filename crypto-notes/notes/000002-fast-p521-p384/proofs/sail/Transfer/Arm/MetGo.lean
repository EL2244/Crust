import Transfer.Arm.LinkGo
import Transfer.GoMet
import NistP.GoSmall.Check.LagCalls
/-! # The premises of UnitsGo can hold -/
noncomputable section
namespace SailArm.Code.Go
open NistP Isa Isa.Core Isa.X86 NistP.GoSmall NistP.GoSmall.Asm NistP.GoSmall.Trace Compose
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! ## Statements (trusted): this one, and those of the theorems -/

abbrev image : Isa.Image := object.link linked

/-! ## Proofs -/

theorem ready : ∃ code, Admits (Starts image 0 [.sve2]) (2 ^ 20) code flags := ⟨_, admits (checked.short _).1.1⟩
theorem units_met : ∀ p ∈ [neon, armv8], ∀ A : Asm.Abi, A.a64 = true → A.guard = false → A.below ≤ 1024 → ∀ size ≤ 2 ^ 15, UnitMet (Starts image 0 [.sve2]) (Away image 0) (places image 0) p A size := fun p hp A a g b _ s =>
  unit_met (dat := spots) ready.choose_spec (List.all_eq_true.1 (show [neon, armv8].all (small · none' spots (2 ^ 20)) = true by decide +kernel) p hp) (spotted (by decide +kernel))
    (away_of (checked.short _).1.1 (by decide) (by decide)) b s (by simp only [Asm.Abi.sp, a, if_true]; decide) (by simp [g])
theorem contracts_met : ∀ c ∈ zeroCallArm 0 :: ([1, 2, 4, 8, 16, 32, 64].flatMap fun g => [6, 9].map (threeCall armv8.data.length 0 g)) ++ [31, 41].flatMap fun N => [false, true].map (lagCall armv8.data.length 0 N),
    ∀ e, Met (Starts image 0 [.sve2]) (Away image 0) (places image 0) armv8 { c with entry := e } (2 ^ 20) := met_all (dat := spots) ready.choose_spec (spotted (by decide +kernel)) (by decide +kernel)

end SailArm.Code.Go
