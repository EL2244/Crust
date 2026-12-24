import NistP.GoSmall.Asm.Woven
import NistP.Spec.Params
import NistP.GoSmall.Asm.Runs.WovenLanes8x0x0
import NistP.GoSmall.Asm.Runs.Woven384x8x0x0
import NistP.GoSmall.Asm.Runs.Woven384x8x0x2
import NistP.GoSmall.Asm.Runs.Woven521x8x0x0
import NistP.GoSmall.Asm.Runs.Woven521x8x0x2
import NistP.GoSmall.Asm.Runs.WovenLanes8x1x0
import NistP.GoSmall.Asm.Runs.Woven384x8x1x0
import NistP.GoSmall.Asm.Runs.Woven384x8x1x2
import NistP.GoSmall.Asm.Runs.Woven521x8x1x0
import NistP.GoSmall.Asm.Runs.Woven521x8x1x2
import NistP.GoSmall.Asm.Runs.WovenLanes16x0x0
import NistP.GoSmall.Asm.Runs.WovenLanes16x0x2
import NistP.GoSmall.Asm.Runs.Woven384x16x0x0
import NistP.GoSmall.Asm.Runs.Woven384x16x0x1
import NistP.GoSmall.Asm.Runs.Woven384x16x0x2
import NistP.GoSmall.Asm.Runs.Woven384x16x0x3
import NistP.GoSmall.Asm.Runs.Woven521x16x0x0
import NistP.GoSmall.Asm.Runs.Woven521x16x0x1
import NistP.GoSmall.Asm.Runs.Woven521x16x0x2
import NistP.GoSmall.Asm.Runs.Woven521x16x0x3
import NistP.GoSmall.Asm.Runs.WovenLanes16x1x0
import NistP.GoSmall.Asm.Runs.WovenLanes16x1x2
import NistP.GoSmall.Asm.Runs.Woven384x16x1x0
import NistP.GoSmall.Asm.Runs.Woven384x16x1x1
import NistP.GoSmall.Asm.Runs.Woven384x16x1x2
import NistP.GoSmall.Asm.Runs.Woven384x16x1x3
import NistP.GoSmall.Asm.Runs.Woven521x16x1x0
import NistP.GoSmall.Asm.Runs.Woven521x16x1x1
import NistP.GoSmall.Asm.Runs.Woven521x16x1x2
import NistP.GoSmall.Asm.Runs.Woven521x16x1x3
/-! # The lookups of avx2_amd64.s -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86 Trace Runs

def woven (g y : ℕ) : List Fn := if g = 8 then if y = 0 then woven8x0 else woven8x1 else if y = 0 then woven16x0 else woven16x1
theorem four {q : ℕ → Prop} (a : q 0) (b : q 1) (c : q 2) (d : q 3) : ∀ j < 4, q j
  | 0, _ => a | 1, _ => b | 2, _ => c | 3, _ => d
theorem cases {q : ℕ → ℕ → Prop} (a : q 8 0) (b : q 8 1) (c : q 16 0) (d : q 16 1) : ∀ g ∈ [8, 16], ∀ y ≤ 1, q g y := fun g hg y hy => by
  obtain rfl | rfl : g = 8 ∨ g = 16 := by simpa using hg
  all_goals obtain rfl | rfl : y = 0 ∨ y = 1 := by omega
  all_goals assumption

/-- STATUS: scanPairs384, as Go linked it, looks entries up in constant time. -/
theorem scanPairs384_ok {env : Env} (hl : Loaded env avx2) : Looks env avx2 "Lgo_scanpairs384" { a64 := false } (pairs false) params384.p :=
  looks_of hl (hs := woven) (cases
    ⟨four lane8x0x0 lane8x0x1 lane8x0x2 lane8x0x3, four ⟨_, woven384x8x0x0⟩ ⟨_, woven384x8x0x1⟩ ⟨_, woven384x8x0x2⟩ ⟨_, woven384x8x0x3⟩⟩
    ⟨four lane8x1x0 lane8x1x1 lane8x1x2 lane8x1x3, four ⟨_, woven384x8x1x0⟩ ⟨_, woven384x8x1x1⟩ ⟨_, woven384x8x1x2⟩ ⟨_, woven384x8x1x3⟩⟩
    ⟨four lane16x0x0 lane16x0x1 lane16x0x2 lane16x0x3, four ⟨_, woven384x16x0x0⟩ ⟨_, woven384x16x0x1⟩ ⟨_, woven384x16x0x2⟩ ⟨_, woven384x16x0x3⟩⟩
    ⟨four lane16x1x0 lane16x1x1 lane16x1x2 lane16x1x3, four ⟨_, woven384x16x1x0⟩ ⟨_, woven384x16x1x1⟩ ⟨_, woven384x16x1x2⟩ ⟨_, woven384x16x1x3⟩⟩)

/-- STATUS: scanPairs521, as Go linked it, looks entries up in constant time. -/
theorem scanPairs521_ok {env : Env} (hl : Loaded env avx2) : Looks env avx2 "Lgo_scanpairs521" { a64 := false } (pairs true) params521.p :=
  looks_of hl (hs := woven) (cases
    ⟨four lane8x0x0 lane8x0x1 lane8x0x2 lane8x0x3, four ⟨_, woven521x8x0x0⟩ ⟨_, woven521x8x0x1⟩ ⟨_, woven521x8x0x2⟩ ⟨_, woven521x8x0x3⟩⟩
    ⟨four lane8x1x0 lane8x1x1 lane8x1x2 lane8x1x3, four ⟨_, woven521x8x1x0⟩ ⟨_, woven521x8x1x1⟩ ⟨_, woven521x8x1x2⟩ ⟨_, woven521x8x1x3⟩⟩
    ⟨four lane16x0x0 lane16x0x1 lane16x0x2 lane16x0x3, four ⟨_, woven521x16x0x0⟩ ⟨_, woven521x16x0x1⟩ ⟨_, woven521x16x0x2⟩ ⟨_, woven521x16x0x3⟩⟩
    ⟨four lane16x1x0 lane16x1x1 lane16x1x2 lane16x1x3, four ⟨_, woven521x16x1x0⟩ ⟨_, woven521x16x1x1⟩ ⟨_, woven521x16x1x2⟩ ⟨_, woven521x16x1x3⟩⟩)

end NistP.GoSmall.Asm
