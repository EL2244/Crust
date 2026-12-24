import NistP.Small.Across.QuietStand
import NistP.Small.Across.Text.Mulx384
import NistP.Small.Text.Mulx384Laws
import NistP.Kernel.Written
/-! # Controls: what the quiet stand-in refuses -/
namespace NistP.Small.Across.QuietFaults
open NistP.Edge Text C384 Text.Mulx384 Seam.Mulx384

def sign := "  return run(c, SIGN, m, c->store + c->base[SECRET], d, k, signature);"
def passes (lines : String) (f := quiet) : Bool :=
  let P := Across.spanned <| C.Program.ofC (C.switches "gcc13 x86 optimised __ELF__ !__APPLE__ !FIXED empty:burn !__mips__ !__powerpc__ !__VSX__ !__has_feature(safe_stack) skew3")
    ((units'.take 4 ++ more ++ units'.drop 4).map (fun u => (u.1, u.2.replace sign lines)) ++ ("driver.c", caller (dump 2) (head 2) [(2, 48)] "own" "0" true) :: heads ++ C.system) (10 + more.length)
  P.funcs.length < 9 || overForgets (P.with "fastp_run_mulx384" (f (runsFor (dump 2) 2 48) Text.Mulx384.free (some (8 * (workWords - 3))))) (dump 2) T parts' numberJobs 9000 2 48

/-- the text passes; with the other stand-in it does not; a byte of k in the memory, after the run or before it in a cell that the run does not read, is refused. -/
#control refused : (passes sign && !passes sign stand &&
    !passes "  int s = run(c, SIGN, m, c->store + c->base[SECRET], d, k, signature);\n  m->w[600] = k[0];\n  return s;" && !passes ("  m->w[7000] = k[0];\n" ++ sign)) = true

end NistP.Small.Across.QuietFaults
