import NistP.Small.Cpu.CFaults
import NistP.Small.Cpu.Bounded
import NistP.Small.Cpu.Carried
import NistP.Small.Cpu.Bypass
/-! # Injected faults against bounded, aimed and store_bypass -/
namespace NistP.Small.Cpu
open Isa Isa.Core Isa.X86 NistP.Edge

/-- TUNED for all cores that are not AMD's, or for another model. -/
#control refused_bounded : othersOk (asking cX86 "@fastp_cpu") ask bounded && othersOk (asking smallX86 "@detect") ask bounded &&
    [("icmp eq i32 %100, 20581", "icmp eq i32 %13, 0"), ("20581", "20582")].all (fun e => (seeded cX86 e.1 e.2).any fun t => !othersOk (asking t "@fastp_cpu") ask bounded) &&
    (seeded smallX86 "20581" "20582").any fun t => !othersOk (asking t "@detect") ask bounded

def aims (p : Isa.Core.Program) : Bool := p.code.all placed && [0, 8, 10].all fun r => let s := carriers p r; carried p r s.1 s.2.1 s.2.2.1 s.2.2.2
/-- The machine with l in the place of its instructions from Lu_enter on -/
def begun (l : List Instr) : Isa.Core.Program := { X86.machine with code := l.zipIdx.foldl (fun c x => c.set ((X86.machine.labels.lookup "Lu_enter").getD 0 + x.2) x.1) X86.machine.code }
def aim (r : ℕ) : Instr := { mn := .s .lea, ops := [.r r 64, .mem { sym := some (.code 5) }] }

/-- An address of code that is stored on the stack, pushed, copied, moved on, stored after a return or behind a call, formed in another register, or given as a number. -/
#control refused_aimed : aims X86.machine && !([[aim 0, { mn := .s .mov, ops := [.mem { base := some 4, size := 8 }, .r 0 64] }, { mn := .s .ret }], [aim 10, { mn := .s .push, ops := [.r 10 64] }],
    [aim 8, { mn := .s .mov, ops := [.r 1 64, .r 8 64] }], [aim 10, { mn := .s .add, ops := [.r 10 64, .imm 8] }, { mn := .s .xchg, ops := [.r 10 64, .r 3 64] }], [aim 0, { mn := .s .mov, ops := [.r 0 8, .imm 0] }, { mn := .s .push, ops := [.r 0 64] }],
    [aim 1], [{ mn := .s .push, ops := [.label (.code 5)] }]].any (aims <| begun ·)) &&
  !aims { X86.machine with code := [{ mn := .s .call, ops := [.label (.code 3)] }, { mn := .s .push, ops := [.r 0 64] }, { mn := .s .ret }, aim 0, { mn := .s .ret }] } &&
  !aims { X86.machine with code := [aim 0, { mn := .s .call, ops := [.label (.code 4)] }, { mn := .s .push, ops := [.r 0 64] }, { mn := .s .ret }, { mn := .s .ret }] }

/-- The two values swapped, or the answer dropped. -/
#control refused_bypass : [("i64 2, i64 4", "i64 4, i64 2"), ("icmp ne i32 %5, 0", "icmp ne i32 0, 0")].all fun e => (seeded cX86 e.1 e.2).any (bypassed · != bypassed cX86)

end NistP.Small.Cpu
