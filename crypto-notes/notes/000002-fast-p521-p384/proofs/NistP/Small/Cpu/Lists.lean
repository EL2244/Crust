import NistP.Small.Cpu.Range
/-! # The values with TUNED that detection returns -/
namespace NistP.Small.Cpu
open Isa NistP.Edge NistP.Edge.Sym NistP.Edge.Isa NistP.SmallBase.Words
set_option maxRecDepth 100000

/-- With TUNED, on x86-64: Ice Lake, other Intel cores with IFMA, Sapphire, Emerald and Granite Rapids, Zen 4, Zen 5, Zen 3, Zen 2, Zen 5 without AVX-512, Skylake servers -/
def tunedX86 : List ℕ := [65539, 66051, 66115, 74243, 67075, 65571, 65699, 65570, 65826, 65698, 65538]
/-- On AArch64: Neoverse V1 without and with SB, V2, N3 under Linux; Apple's cores before and from M4 on, by reading -/
def tunedA64 : List ℕ := [327948, 327964, 330012, 67868, 65820, 65948]

/-- STATUS: on AArch64 under Linux, the values with TUNED are in `tunedA64` if DIT is reported, SVE2 only with SB, and SVE2 on N3. -/
theorem tuned_a64 : ∀ k ∈ exact, let v := k.want.toNat; v.testBit 16 → v.testBit 3 → (v.testBit 11 → v.testBit 4) → (v.testBit 11 ∨ v.testBit 18) → v ∈ tunedA64 := by decide +kernel

end NistP.Small.Cpu
