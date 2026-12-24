import NistP.Small.Init.HandedSaved
import NistP.Small.Init.HandedPeer
/-! # The chains without routines, for every return address and all saved registers -/
namespace NistP.Small.Init
open Isa NistP.Edge NistP.Edge.Sym NistP.Small.Text NistP.Small.Prep
set_option maxRecDepth 100000
variable {env : Isa.Core.Env}

/-- STATUS: handed384, for all return addresses and saved registers. -/
theorem handed384_saved (hl : Isa.Core.Loaded env X86.machine) : let D := Text.Mulx384.dump 2
    HandedSaved env X86.machine sysV (X86.call X86.machine (X86.field "mulx384")) X86.writerRun (X86.state D) P384 formatMulx384 D D [0, 4] pacesOf
      (written% (Mulx384.maker 2 1)) (written% (Clang.Mulx384.writer 2 0 0 none)) (written% (Text.Mulx384.clang 2 6 4 48)) (Text.Mulx384.head 2) (Mulx384.known 2) 4 48 :=
  .plain (.inl rfl) (all_laid Seam.Mulx384.D (by simp [dumps]) Seam.Mulx384.D.constants) ⟨by decide, by kernel_decide⟩ (saved_mulx384 hl 2)
    Mulx384.init2 Clang.Mulx384.key_2_0_none Text.Mulx384.clang4_2_48

/-- STATUS: handed_ifma, for all return addresses and saved registers. -/
theorem handed_ifma_saved (hl : Isa.Core.Loaded env X86.machine) : let D := Text.Ifma384.dump 163
    HandedSaved env X86.machine sysV (X86.call X86.machine (X86.field "ifma384")) X86.writerRun (X86.state D) P384 X86.formatIfma384 D D [2, 6] pacesOf
      (written% (Ifma384.maker 163 7)) (written% (Clang.Ifma384.writer 163 2 0 none)) (written% (Text.Ifma384.text 163 0 4 48 "own")) (Text.Ifma384.head 163) (Ifma384.known 163) 4 48 :=
  .plain (.inl rfl) (all_laid Seam.Ifma384.D (by simp [dumps]) Seam.Ifma384.D.constants) ⟨by decide, by kernel_decide⟩ (saved_ifma384 hl 163)
    Ifma384.init163 Clang.Ifma384.key_163_2_none Text.Ifma384.function4_163_48_0_own

/-- STATUS: handed521, for all return addresses and saved registers. -/
theorem handed521_saved (hl : Isa.Core.Loaded env A64.machine) : ∀ dit ∈ [0, 1], let D := Text.Neon521.dump 4
    HandedSaved env A64.machine (A64.aapcs dit) (A64.call A64.machine A64.field521) A64.writerRun A64.state P521 neon521 D D (List.range 16) pacesOf
      (written% (Neon521.maker 4 1)) (written% (Clang.Neon521.writer 4 0 0 none)) (written% (Text.Neon521.clang 4 0 4 64)) (Text.Neon521.head 4) (Neon521.known 4) 4 64 := fun _ h =>
  .plain (.inl rfl) (all_laid Seam.Neon521.D (by simp [dumps]) _) ⟨by decide, by kernel_decide⟩ (saved_neon521 hl 4 _ h) Neon521.init4 Clang.Neon521.key_4_0_none Text.Neon521.clang4_4_64

/-- STATUS: handed_peer, for all return addresses and saved registers. -/
theorem handed_peer_saved (hl : Isa.Core.Loaded env X86.machine) : let D := Text.Mulx384.dump 2
    HandedSaved env X86.machine sysV (X86.call X86.machine (X86.field "mulx384")) X86.writerRun (X86.state D) P384 formatMulx384 D D [0, 4] pacesOf
      (written% (Mulx384.maker 2 1)) (written% (Clang.Mulx384.writer 2 0 3 none)) (written% (Text.Mulx384.clang 2 7 5 0)) (Text.Mulx384.head 2) (Mulx384.known 2) 5 0 :=
  .plain (.inr rfl) (all_laid Seam.Mulx384.D (by simp [dumps]) Seam.Mulx384.D.constants) ⟨by decide, by kernel_decide⟩ (saved_mulx384 hl 2)
    Mulx384.init2 Clang.Mulx384.peer_2_0_none Text.Mulx384.clang5_2_0

end NistP.Small.Init
