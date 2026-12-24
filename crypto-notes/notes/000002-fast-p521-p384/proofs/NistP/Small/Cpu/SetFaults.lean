import NistP.Small.Cpu.Sets
/-! # Injected faults in choose_set of curve.c -/
namespace NistP.Small.Cpu
open Isa NistP.Edge NistP.Small.Text

def setOk (P : Program) (field : ℕ) (f : String) : Bool := (leaves P (setting field) 12 []).any (·.all fun x =>
  (setsOf f).all (·.ok x.1 { x.2 with outs := x.2.outs.take x.1.length ++ .c 0 :: x.2.outs.drop x.1.length }))
open C384 Ifma384 in
def changed (a b : String) : Program :=
  C.Program.ofC (C.switches "gcc13 x86 optimised __ELF__ !__APPLE__ !FIXED empty:burn !__mips__ !__powerpc__ !__VSX__ !__has_feature(safe_stack) skew0")
    ((units'.take 4 ++ more ++ units'.drop 4).map (fun u => (u.1, u.2.replace a b)) ++ heads ++ C.system) (9 + more.length)

/-- no test of TUNED or SPACED, two sets exchanged, another bit, routines for the narrow fields. -/
#control refused_sets : [(2, "mulx384"), (4, "ifma384"), (6, "avx2384"), (14, "ifma128384")].all (fun f => setOk (x86Build "") f.1 f.2) &&
    [("!(cpu & FASTP_TUNED) || field < KIND_MULX", "field < KIND_MULX", 4, "ifma384"), ("KIND_IFMA / 2 && cpu & FASTP_SPACED", "KIND_IFMA / 2 && 0", 2, "mulx384"), ("ZEN2 : ZEN3", "ZEN3 : ZEN2", 6, "avx2384"),
      ("cpu & FASTP_SHORT) return GRANITE", "cpu & FASTP_PACED) return GRANITE", 4, "ifma384"), ("field >= KIND_NARROW", "field > KIND_NARROW", 14, "ifma128384")].all
      fun e => !setOk (changed e.1 e.2.1) e.2.2.1 e.2.2.2 && (leaves (changed e.1 e.2.1) (setting e.2.2.1) 12 []).isSome

end NistP.Small.Cpu
