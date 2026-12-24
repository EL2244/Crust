import NistP.Small.X86.Parts.LeMulx384
import NistP.Small.Check.Settle
import Isa.Include
/-! # Controls: a run that leaves something of its caller in the memory is refused -/
namespace NistP.Small.X86
open Isa Isa.Core Isa.X86

/-- Whether program 11 passes with the fence of enter replaced: the check of its results, and the check with all that it leaves. -/
def leaving (s : String) : Bool × Bool :=
  let p := Program.ofText [(include_str "machine.S").replace "vldmxcsr 68(%rsp)\n  lfence" ("vldmxcsr 68(%rsp)\n  " ++ s)]
  let (F, D) := (field "mulx384", Dumps.mulx384)
  let rs := (askFound p F).map askReady
  let us := findUnits p F rs [[D.run 11]]
  ((unitsOf p F params384.p params384.n mulx384 rs us).any fun d => caseOk p F mulx384_le d D ([0], 11),
    (wideUnits p F params384.p params384.n mulx384 rs (widenAll p us)).any fun d => settledOk p F mulx384_le d D ([0], 11))

#control leaves_nothing : ["lfence", "movq %rdi, 3360(%r14)"].all (leaving · == (true, true)) = true
/-- A saved register, a free register, a vector register, a byte of one. -/
#control leaves_caller : ["movq %rbx, 3360(%r14)", "movq %r10, 3360(%r14)", "vmovdqu %ymm5, 3328(%r14)", "movb %bl, 3360(%r14)"].all (leaving · == (true, false)) = true

end NistP.Small.X86
