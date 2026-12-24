import NistP.Small.Clang.ReadFaults
import NistP.Small.Cpu.Needed
/-! # Injected faults in cpu.c as lowered and in the assembly -/
namespace NistP.Small.Cpu
open Isa NistP.Edge

/-- The text with a place changed, which has to be there, if it is still read. -/
def seeded (t a b : String) : Option String := if (t.splitOn a).length > 1 && Clang.stillRead t (t.replace a b) then some (t.replace a b) else none

/-- no test of OSXSAVE, AVX, BMI1, a part of XCR0, IFMA, VBMI2 or the highest leaf. -/
#control refused_cpu :
    [("134217728", "268435456"), ("268435456", "134217728"), ("524584", "524580"), (", 230", ", 102"), ("-1071448064", "-1073545216"), ("%50, 64", "%50, 66"), ("[ 2, %49 ]", "[ 3, %49 ]"), ("icmp ult i32", "icmp ugt i32")].all
        (fun e => (seeded cX86 e.1 e.2).any fun t => !casesOk (asking t "@fastp_cpu") ask (x86 0x127e3)) && casesOk (asking cX86 "@fastp_cpu") ask (x86 0x127e3)

/-- other bits of AT_HWCAP, SB or SVE2 never, MIDR_EL1 without HWCAP_CPUID, another part or mask, LANES at any length of vectors or on N3; MULX or IFMA only with one more bit. -/
#control refused_finds : othersOk (asking cA64 "@fastp_cpu") ask exact && [(", 24\n", ", 25\n"), (", 29\n", ", 28\n"), ("%34, 16", "%34, 0"), ("%41, 2048", "%41, 0"), (", 22\n", ", 23\n"), ("%38, 1", "%38, 2"), ("%37, %39", "%39, %39"),
      ("%1, 11", "%1, 12"), ("1090573552", "1090573568"), ("4278255600", "4278255360"), ("%12, 16", "%12, 32"), ("[ %13, %10 ]", "[ true, %10 ]"), ("%24 = or i32 %20, %16", "%24 = or i32 %20, %18")].all
      (fun e => (seeded cA64 e.1 e.2).any fun t => !othersOk (asking t "@fastp_cpu") ask exact) &&
    (seeded cX86 "524584" "524585").any (fun t => !setsOk (asking t "@fastp_cpu") ask [reported (1, mulx) 13]) &&
    (seeded cX86 "-1071448064" "-1071448063").any fun t => !setsOk (asking t "@fastp_cpu") ask [reported (0, ifma) 13]

/-- mulx384 needs each of its features, ifma384 more than these, PREFETCHW and VBMI2, and an instruction of AVX-512 in shared code is seen. -/
#control refused_fields : mulx.all (fun f => !needsOk X86.machine ((X86.machine.labels.lookup "fastprun_mulx384").getD 0) (mulx.erase f)) &&
    [mulx, ifma, .prfchw :: ifma.erase .vbmi2].all (!needsOk X86.machine ((X86.machine.labels.lookup "fastprun_ifma384").getD 0) ·) &&
    !needsOk { X86.machine with code := X86.machine.code.set ((X86.machine.labels.lookup "Lu_enter").getD 0) (X86.machine.code.getD ((X86.machine.labels.lookup "Lu_leave512").getD 0 + 2) default) }
      ((X86.machine.labels.lookup "fastprun_mulx384").getD 0) mulx

/-- TUNED without the test of FMA, and AVX2 for another vendor. -/
#control refused_fused : [(", 4096\n", ", 8192\n"), ("1752462657", "1752462658")].all fun e => (seeded cX86 e.1 e.2).any fun t => !othersOk (asking t "@fastp_cpu") ask fused

end NistP.Small.Cpu
