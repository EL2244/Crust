import Challenge
/-! # Controls on the observer -/
namespace PQ.Witness.Watched
open Isa Isa.Core

def one (i : Instr) : Program := ⟨[i], [], []⟩
def load : Instr := { mn := .s .mov, ops := [.r 0 64, .mem { base := some 7, size := 8 }], sees := observer }
def move : Instr := { mn := .a (.fmovGen true 0 1), sees := observer }
def shows (i : Instr) : Option Nat := (sem i).map (·.leaks.length)

theorem good : Watched (one load) ∧ Watched (one move) := by simp [Watched, one, load, move]

/-- A plain load and `fmov` show their word. They show nothing if the load is marked as for public data, if `fmov` is read under the standard
rules, or if an instruction brings its own meaning, and none of these is `Watched`. -/
theorem shown : shows load = some 1 ∧ shows move = some 1 ∧ shows { load with forPublic := true } = some 0 ∧
    shows { move with sees := .standard } = some 0 ∧ shows { load with mn := .micro {} } = some 0 := by decide +kernel
theorem exempt : ¬Watched (one { load with forPublic := true }) := by simp [Watched, one]
theorem standard : ¬Watched (one { move with sees := .standard }) := by simp [Watched, one, observer, Observer.standard]
theorem own : ¬Watched (one { load with mn := .micro {} }) := by simp [Watched, one]

/-- Each standard rule is among those of the claims. -/
theorem rules : ∀ r ∈ Observer.standard, r ∈ observer := by decide

/-- An addition is plain. Each of the others has a meaning in the model and is not plain. -/
def x86 (m : X86.SMn) (ops : List Operand) : Instr := { mn := .s m, ops, sees := observer }
def vec (m : X86.VMn) (ops : List Operand) : Instr := { mn := .v m, ops, sees := observer }
def arm (m : A64.Ins) : Instr := { mn := .a m, sees := observer }
instance (l : List Operand) : Decidable (∃ s, l = [.label s]) := decidable_of_iff (l matches [.label _]) (by split <;> simp_all)
instance (i : Instr) : Decidable (Plain i) := by unfold Plain; infer_instance
theorem plain : Plain (x86 .add [.r 0 64, .r 1 64]) ∧ Plain (x86 .imul [.r 0 64, .r 1 64]) ∧ Plain load ∧ Plain move := by decide +kernel
theorem products : ∀ i ∈ [x86 .mul [.r 1 64], x86 .imul [.r 1 64], x86 .mulx [.r 0 64, .r 1 64, .r 3 64], arm (.mulh false 0 1 2), arm (.maddl false false 0 1 2 31)],
    (sem i).isSome ∧ ¬Plain i := by decide +kernel
theorem modes : ∀ i ∈ [vec .vldmxcsr [.mem { base := some 7 }], x86 .repStosq [.label (.code 0)]], (sem i).isSome ∧ ¬Plain i := by decide +kernel
theorem shifts : ∀ i ∈ [x86 .shl [.r 0 64, .r 1 8], x86 .shlx [.r 0 64, .r 1 64, .r 2 64], x86 .bt [.r 0 64, .r 1 64], x86 .bzhi [.r 0 64, .r 1 64, .r 2 64],
    arm (.shiftv .lsl true 0 1 2), arm (.v3 .srshl ⟨32, 4⟩ 0 1 2), arm (.vshift .srsra false ⟨32, 4⟩ 0 1 3)], (sem i).isSome ∧ ¬Plain i := by decide +kernel
theorem jumps : ∀ i ∈ [x86 .jmp [.r 0 64], x86 .call [.r 0 64], arm (.br false 0),
    x86 .lea [.r 0 64, .mem { rel := true }]], (sem i).isSome ∧ ¬Plain i := by decide +kernel
theorem floats : ∀ i ∈ [vec .vaddpd [.v 0 256, .v 1 256, .v 2 256], vec .vcvtqq2pd [.v 0 256, .v 1 256], vec .vcvtpd2qq [.v 0 256, .v 1 256],
    vec .vreducepd [.v 0 256, .v 1 256, .imm 0], x86 .div [.r 1 64], arm (.udiv true 0 1 2), arm (.v3 .fadd ⟨64, 2⟩ 0 1 2),
    arm (.vunary .fneg false ⟨64, 2⟩ 0 1)], (sem i).isSome ∧ ¬Plain i := by decide +kernel
theorem loads : ∀ i ∈ [x86 .movsx [.r 0 64, .mem { base := some 7, size := 4 }], x86 .movbe [.r 0 64, .mem { base := some 7, size := 8 }],
    arm (.ld 4 true true 0 (.off 1 0))], (sem i).isSome ∧ ¬Plain i := by decide +kernel
theorem scalable : ∀ i ∈ [arm (.z3 256 .umulh 64 0 1 2), arm (.zcmpImm 256 false 64 1 0 2 0)], (sem i).isSome ∧ ¬Plain i := by decide +kernel
theorem widening : ∀ i ∈ [arm (.vlong .umull false ⟨64, 2⟩ 0 1 2), arm (.madd true true 0 1 2 3), arm (.bitfield .sbfm true 0 1 2 3), arm (.tbl true true 0 [1] 2),
    arm (.vimm true true 0 1)], (sem i).isSome ∧ ¬Plain i := by decide +kernel
theorem stored : ∀ m ∈ [X86.SMn.jmp, .call], ¬Plain (x86 m [.mem { base := some 7, size := 8 }]) := by decide +kernel
theorem moves : Plain (x86 (.cmov .b) [.r 0 64, .r 1 64]) ∧ let i := x86 (.cmov .b) [.r 0 64, .mem { base := some 7, size := 8 }]
    (sem i).isSome ∧ ¬Plain i := by decide +kernel
theorem made : ¬Plain { load with mn := .micro {} } := by decide +kernel

open Top in
/-- The claim covers every file of the eight targets. -/
theorem files (h : Challenge.watched) : ∀ p ∈ avx2Asm ++ avx512yAsm ++ avx512Asm ++ zenAsm ++ neonAsm ++ sha3Asm ++ v2Asm ++ appleAsm, Watched p ∧ ∀ i ∈ p.code, Plain i := by
  simp only [avx2Asm, avx512yAsm, avx512Asm, zenAsm, neonAsm, sha3Asm, v2Asm, appleAsm, List.cons_append, List.nil_append, List.forall_mem_cons]
  refine ⟨?_, ?_⟩ <;> repeat' first | exact h _ (by simp [x86Files, a64Files]) | exact fun _ m => nomatch m | refine ⟨?_, ?_⟩

end PQ.Witness.Watched
