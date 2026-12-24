import NistP.Small.Text.Choice
import NistP.Small.Text.Ifma384
import NistP.Small.Text.Neon384
/-! # The field that is chosen, in all builds -/
namespace NistP.Small.Text
open NistP.Edge
set_option maxRecDepth 100000

open C384 Ifma384 in
def x86Build (others : String) : Program :=
  C.Program.ofC (C.switches s!"gcc13 x86 optimised __ELF__ !__APPLE__ !FIXED empty:burn !__mips__ !__powerpc__ !__VSX__ !__has_feature(safe_stack) skew0 {others}") (units'.take 4 ++ more ++ units'.drop 4 ++ heads ++ C.system) (9 + more.length)
written x86Builds : List (ℕ × Program) := (List.range 64).map fun s => (s, x86Build (leftOut s))
/-- STATUS: on x86-64, under all switches FASTP_NO_*, choose of curve.c picks the field by the bits IFMA, MULX, AVX2 and NARROW. -/
theorem chooses_x86 : x86Builds.map (·.1) = List.range 64 ∧ ∀ b ∈ x86Builds, Chooses b.2 384 (fieldWithout b.1 0) ∧ Chooses b.2 521 (fieldWithout b.1 1) := .intro (by kernel_decide) fun b h =>
  ⟨chooses (only_x86 _ _) ((show ∀ b ∈ x86Builds, Walks b.2 rules [] (choice 384) (fans 0 0 (fun _ => true) (chosen bitsX86 (fieldWithout b.1 0))) by each_way [] (fun _ => Plot.fan)) b h),
   chooses (only_x86 _ _) ((show ∀ b ∈ x86Builds, Walks b.2 rules [] (choice 521) (fans 0 0 (fun _ => true) (chosen bitsX86 (fieldWithout b.1 1))) by each_way [] (fun _ => Plot.fan)) b h)⟩

open C384 Neon384 in
def a64Build (others : String) : Program :=
  C.Program.ofC (C.switches s!"gcc13 aarch64 optimised __ELF__ !__APPLE__ !FIXED empty:burn !__mips__ !__powerpc__ !__VSX__ !__has_feature(safe_stack) skew0 {others}") (units'.take 4 ++ more ++ units'.drop 4 ++ heads ++ C.system) (9 + more.length)
written a64Builds : List (String × Program) := ["", "FASTP_NO_SVE", "FASTP_NO_ASM"].map fun s => (s, a64Build s)
/-- STATUS: on AArch64, without a switch, with FASTP_NO_SVE and with FASTP_NO_ASM, choose of curve.c picks the field by the bits A64, PAIRS and SVE2. -/
theorem chooses_a64 : a64Builds.map (·.1) = ["", "FASTP_NO_SVE", "FASTP_NO_ASM"] ∧ ∀ b ∈ a64Builds, Chooses b.2 384 (fieldA64 b.1 0) ∧ Chooses b.2 521 (fieldA64 b.1 1) := .intro (by kernel_decide) fun b h =>
  ⟨chooses (only_a64 _ _) ((show ∀ b ∈ a64Builds, Walks b.2 rules [] (choice 384) (fans 0 0 (fun _ => true) (chosen bitsA64 (fieldA64 b.1 0))) by each_way [] (fun _ => Plot.fan)) b h),
   chooses (only_a64 _ _) ((show ∀ b ∈ a64Builds, Walks b.2 rules [] (choice 521) (fans 0 0 (fun _ => true) (chosen bitsA64 (fieldA64 b.1 1))) by each_way [] (fun _ => Plot.fan)) b h)⟩

end NistP.Small.Text
