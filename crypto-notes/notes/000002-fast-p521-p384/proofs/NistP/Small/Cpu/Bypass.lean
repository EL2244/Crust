import NistP.Small.Cpu.Main
/-! # What fastp_store_bypass asks of the system -/
namespace NistP.Small.Cpu
open Isa NistP.Edge NistP.Edge.Sym NistP.Edge.Isa NistP.SmallBase.Words
set_option maxRecDepth 100000

/-- fastp_store_bypass on the first word, where prctl succeeds just on the arguments 53, 0, v, 0, 0 -/
def bypassing (t : String) (v : ℕ) : Program := pairing (t.replace "call i32 (i32, ...) @prctl(i32 noundef 53," "call i32 @system(i32 noundef 53," ++ s!"
define i32 @system(i32 %a, i64 %b, i64 %c, i64 %d, i64 %e) \{
  %1 = zext i32 %a to i64
  %2 = xor i64 %1, 53
  %3 = xor i64 %c, {v}
  %4 = or i64 %2, %3
  %5 = or i64 %4, %b
  %6 = or i64 %5, %d
  %7 = or i64 %6, %e
  %8 = icmp ne i64 %7, 0
  %9 = zext i1 %8 to i32
  ret i32 %9
}
define i64 @bypass(i64 %a, i64 %b) \{
  %1 = trunc i64 %a to i32
  %2 = call i32 @fastp_store_bypass(i32 %1)
  %3 = zext i32 %2 to i64
  ret i64 %3
}
") "@bypass"
def bypassed (t : String) : List (List (Option Edge.Val)) := [2, 4].map fun v => result (bypassing t v) [(0, 0), (1, 0), (256, 0), (2 ^ 31, 0)]
written bypasses : List Program := [cX86, cA64].flatMap fun t => [2, 4].map (bypassing t)

/-- STATUS: under Linux, fastp_store_bypass asks for PR_SPEC_DISABLE (4) on 0 and for PR_SPEC_ENABLE (2) on 1, 256 and 2^31, and returns 0 just if the system agrees. -/
theorem store_bypass : bypasses.map (result · [(0, 0), (1, 0), (256, 0), (2 ^ 31, 0)]) = ([[1, 0, 0, 0], [0, 1, 1, 1], [1, 0, 0, 0], [0, 1, 1, 1]].map (·.map fun v => some (.int v))) := by decide +kernel

end NistP.Small.Cpu
