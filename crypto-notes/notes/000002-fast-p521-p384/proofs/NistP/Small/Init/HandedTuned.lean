import NistP.Small.Init.HandedBy
import NistP.Small.Init.AnyMode
import NistP.Small.Init.Called
import NistP.Small.Init.Mulx384Tuned65538
import NistP.Small.Init.Neon521Tuned65924
import NistP.Small.Init.Ifma384At65601
import NistP.Small.Clang.Mulx384AnyKey
import NistP.Small.Clang.Mulx384AnyPeer
import NistP.Small.Clang.Neon521AnyKey
import NistP.Small.Clang.Ifma384At65601
import NistP.Small.Whole.X86
import NistP.Small.Whole.A64
/-! # Init, prepare and the call that takes the key or peer in a row, under TUNED -/
namespace NistP.Small.Init
open Isa NistP.Edge NistP.Edge.Sym NistP.Small.Text NistP.Small.Prep
set_option maxRecDepth 100000
variable {env : Isa.Core.Env}

/-- STATUS: as handed384, with the routines of cpu 65538. -/
theorem handed_tuned384 (hl : Isa.Core.Loaded env X86.machine) : let D := Text.Mulx384.dump 65538
    HandedBy env X86.machine sysV (X86.call X86.machine (X86.field "mulx384")) X86.writerRun (X86.state D) P384 formatMulx384 D ((Text.Mulx384.Tuned.head 65538).getD 169 0) [0, 4] (X86.Routine.pacesAt (Text.Mulx384.Tuned.dump 65538) 0 0)
      (written% (Mulx384.Any.maker 0 66083 65538 Clang.x86 (Text.Mulx384.Tuned.head 65538))) (written% (Clang.Mulx384.anyWriter 0 0 35 2)) (written% (Text.Mulx384.Tuned.clang 65538 6 4 48)) (Text.Mulx384.Tuned.head 65538) (Mulx384.known 2) 4 48 := 
  .of (.inl rfl) (all_laid Seam.Mulx384.D (by simp [dumps]) Seam.Mulx384.D.constants) ⟨by decide, by kernel_decide⟩ (joined_mulx384 hl 65538) (Prep.joined_mulx384 hl 65538 0 (by decide))
    Mulx384.Any.init65538_0 Clang.Mulx384.any_key_2_0 (let ⟨T, W, J⟩ := Text.joined_mulx384_65538 hl; ⟨T, J.1, Text.Mulx384.Tuned.clang4_65538 W⟩)

/-- STATUS: as handed_peer, likewise. -/
theorem handed_tuned_peer (hl : Isa.Core.Loaded env X86.machine) : let D := Text.Mulx384.dump 65538
    HandedBy env X86.machine sysV (X86.call X86.machine (X86.field "mulx384")) X86.writerRun (X86.state D) P384 formatMulx384 D ((Text.Mulx384.Tuned.head 65538).getD 169 0) [0, 4] (X86.Routine.pacesAt (Text.Mulx384.Tuned.dump 65538) 0 0)
      (written% (Mulx384.Any.maker 0 66083 65538 Clang.x86 (Text.Mulx384.Tuned.head 65538))) (written% (Clang.Mulx384.anyWriter 0 3 35 2)) (written% (Text.Mulx384.Tuned.clang 65538 7 5 0)) (Text.Mulx384.Tuned.head 65538) (Mulx384.known 2) 5 0 := 
  .of (.inr rfl) (all_laid Seam.Mulx384.D (by simp [dumps]) Seam.Mulx384.D.constants) ⟨by decide, by kernel_decide⟩ (joined_mulx384 hl 65538) (Prep.joined_mulx384 hl 65538 3 (by decide))
    Mulx384.Any.init65538_0 Clang.Mulx384.any_peer_2_0 (let ⟨T, W, J⟩ := Text.joined_mulx384_65538 hl; ⟨T, J.1, Text.Mulx384.Tuned.clang5_65538 W⟩)

/-- STATUS: as handed_ifma, with the routines of cpu 65601, which see bit 0 of PACE. -/
theorem handed_tuned_ifma (hl : Isa.Core.Loaded env X86.machine) : let D := Text.Ifma384.dump 65601
    HandedBy env X86.machine sysV (X86.call X86.machine (X86.field "ifma384")) X86.writerRun (X86.state D) P384 X86.formatIfma384 D ((Text.Ifma384.Tuned.head 65601).getD 169 0) [1, 5] (X86.Routine.pacesAt (Text.Ifma384.Tuned.dump 65601) 1 1)
      (written% (Ifma384.Any.maker 7 4294967295 65601 Clang.x86 (Text.Ifma384.Tuned.head 65601))) (written% (Clang.Ifma384.anyWriter 2 0 4294967295 65601)) (written% (Text.Ifma384.Tuned.clang 65601 5 4 48)) (Text.Ifma384.Tuned.head 65601) (Ifma384.known 3) 4 48 := 
  .of (.inl rfl) (all_laid Seam.Ifma384.D (by simp [dumps]) Seam.Ifma384.D.constants) ⟨by decide, by kernel_decide⟩ (joined_ifma384 hl 65601) (Prep.joined_ifma384 hl 65601 0 (by decide))
    Ifma384.Any.at65601_7 Clang.Ifma384.key_at65601 (let ⟨T, W, J⟩ := Text.joined_ifma384_65601_1 hl; ⟨T, J.1, Text.Ifma384.Tuned.clang4_65601 W⟩)

/-- STATUS: as handed521, with the routines of cpu 65924. -/
theorem handed_tuned521 (hl : Isa.Core.Loaded env A64.machine) : ∀ dit ∈ [0, 1], let D := Text.Neon521.dump 65924
    HandedBy env A64.machine (A64.aapcs dit) (A64.call A64.machine A64.field521) A64.writerRun A64.state P521 neon521 D ((Text.Neon521.Tuned.head 65924).getD 169 0) (List.range 16) pacesOf
      (written% (Neon521.Any.maker 3 330116 65924 Clang.a64 (Text.Neon521.Tuned.head 65924))) (written% (Clang.Neon521.anyWriter 0 0 2308 260)) (written% (Text.Neon521.Tuned.clang 65924 0 4 66)) (Text.Neon521.Tuned.head 65924) (Neon521.known 4) 4 66 := fun _ h =>
  .of (.inl rfl) (all_laid Seam.Neon521.D (by simp [dumps]) _) ⟨by decide, by kernel_decide⟩ (joined_neon521 hl 65924 _ h) (Prep.joined_neon521 hl 65924 _ h 0 (by decide))
    ((any_neon521 65924).2 _ _ Neon521.Any.init65924_3) ((any_neon521 65924).1 _ Clang.Neon521.any_key_260_0) (let ⟨T, W, J⟩ := Text.tuned_neon521_65924 hl; ⟨T, (J 65924 _ h).1, Text.Neon521.Tuned.clang4_65924 W⟩)

end NistP.Small.Init
