import NistP.Small.X86.StubShape
import NistP.Small.X86.Stubs.Avx2384
import NistP.Small.X86.Stubs.Avx2521
import NistP.Small.X86.Stubs.Ifma384
import NistP.Small.X86.Stubs.Ifma521
import NistP.Small.X86.Stubs.Ifma128384
import NistP.Small.X86.Stubs.Ifma128521
import NistP.Small.X86.Stubs.Mulx384
import NistP.Small.X86.Stubs.Mulx521
/-! # The stubs call the machine on the dumped programs

The text of the stubs is a written-out value.  This file reads, in the kernel, what their code passes to the machine. -/
namespace NistP.Small.X86.StubCalls
open Isa Isa.Core Isa.X86
set_option maxRecDepth 100000

def enters (p : Program) (names : List (String × ℕ)) (f : String) (i : ℕ) : Bool := entersAt p names f i (Stub.pace i) (Stub.kind i)
def calls (p : Program) (names : List (String × ℕ)) (f : String) (D : Dump) (k : ℕ) : Bool := callsOn p names f k (Stub.case D k)

def Calls (p : Program) (names : List (String × ℕ)) (f : String) (D : Dump) : Prop :=
  (∀ i < 112, enters p names f i = true) ∧ ∀ k < 4, calls p names f D k = true

instance {p names f D} : Decidable (Calls p names f D) := inferInstanceAs (Decidable (_ ∧ _))

/-- STATUS: the 112 cases differ from the first four in the word PACE alone, which `setUp` takes from r11. -/
theorem setUp_case (D : Dump) (i : ℕ) : setUp (Stub.case D i) = setUp (Stub.case D (Stub.kind i)) := by
  have c (v w : ℕ) (f : ℕ × ℕ → List Instr) (a : List Instr) :
      ((D.paced v).constants.zipIdx.map (·.swap)).flatMap (fun c => if c.1 = 119 then a else f c) =
      ((D.paced w).constants.zipIdx.map (·.swap)).flatMap (fun c => if c.1 = 119 then a else f c) := by
    simp only [List.flatMap, List.map_map, Dump.paced]
    congr 1
    refine List.ext_getElem (by simp) fun j _ _ => ?_
    by_cases e : j = 119
    · simp [e]
    · simp [e, List.getElem_set_ne (Ne.symm e)]
  have k : Stub.kind (Stub.kind i) = Stub.kind i := by unfold Stub.kind; split_ifs <;> omega
  simp only [Stub.case, k, Dump.run_paced, setUp]
  rw [c (Stub.pace i) (Stub.pace (Stub.kind i))]

found size : ℕ := machine.code.length
theorem size_eq : machine.code.length = size := by kernel_decide
theorem drop_more {p : Program} {n} (h : p.code.length = n) (code names e) : (Stub.more p code names).code.drop e = if n ≤ e then code.drop (e - n) else (p.code ++ code).drop e := by
  subst h; split
  · rw [Stub.more, List.drop_append, List.drop_of_length_le ‹_›]; rfl
  · rfl
theorem drop_machine (code names e) : (Stub.more machine code names).code.drop e = if size ≤ e then code.drop (e - size) else (machine.code ++ code).drop e := drop_more (p := machine) size_eq code names e
local macro "short " p:ident : tactic => `(tactic| (simp only [Calls, enters, calls, entersAt, callsOn, $p:ident, drop_machine]; decide +kernel))

theorem calls_avx2384 : Calls StrictAvx2384.prog StrictAvx2384.stubs.labels "avx2384" Dumps.avx2384 := by short StrictAvx2384.prog
theorem calls_avx2521 : Calls StrictAvx2521.prog StrictAvx2521.stubs.labels "avx2521" Dumps.avx2521 := by short StrictAvx2521.prog
theorem calls_ifma384 : Calls StrictIfma384.prog StrictIfma384.stubs.labels "ifma384" Dumps.ifma384 := by short StrictIfma384.prog
theorem calls_ifma521 : Calls StrictIfma521.prog StrictIfma521.stubs.labels "ifma521" Dumps.ifma521 := by short StrictIfma521.prog
theorem calls_ifma128384 : Calls StrictIfma128384.prog StrictIfma128384.stubs.labels "ifma128384" Dumps.ifma128384 := by short StrictIfma128384.prog
theorem calls_ifma128521 : Calls StrictIfma128521.prog StrictIfma128521.stubs.labels "ifma128521" Dumps.ifma128521 := by short StrictIfma128521.prog
theorem calls_mulx384 : Calls StrictMulx384.prog StrictMulx384.stubs.labels "mulx384" Dumps.mulx384 := by short StrictMulx384.prog
theorem calls_mulx521 : Calls StrictMulx521.prog StrictMulx521.stubs.labels "mulx521" Dumps.mulx521 := by short StrictMulx521.prog

/-- STATUS: the code of each of the 896 stubs writes the program and the constants of its case of the dump, with its value of PACE, and then calls the entry of its field on them. -/
theorem stubs_call : Calls StrictAvx2384.prog StrictAvx2384.stubs.labels "avx2384" Dumps.avx2384 ∧
    Calls StrictAvx2521.prog StrictAvx2521.stubs.labels "avx2521" Dumps.avx2521 ∧
    Calls StrictIfma384.prog StrictIfma384.stubs.labels "ifma384" Dumps.ifma384 ∧
    Calls StrictIfma521.prog StrictIfma521.stubs.labels "ifma521" Dumps.ifma521 ∧
    Calls StrictIfma128384.prog StrictIfma128384.stubs.labels "ifma128384" Dumps.ifma128384 ∧
    Calls StrictIfma128521.prog StrictIfma128521.stubs.labels "ifma128521" Dumps.ifma128521 ∧
    Calls StrictMulx384.prog StrictMulx384.stubs.labels "mulx384" Dumps.mulx384 ∧
    Calls StrictMulx521.prog StrictMulx521.stubs.labels "mulx521" Dumps.mulx521 :=
  ⟨calls_avx2384, calls_avx2521, calls_ifma384, calls_ifma521, calls_ifma128384, calls_ifma128521, calls_mulx384, calls_mulx521⟩

/-- STATUS: control: with the call taken out, or with the dump of another field, the test fails. -/
theorem stubs_refused : calls (Stub.more machine (StrictMulx384.stubs.code.map fun i => if i.mn = .s .call then { mn := .s .nop } else i) StrictMulx384.stubs.labels) StrictMulx384.stubs.labels "mulx384" Dumps.mulx384 1 = false ∧
    calls StrictMulx384.prog StrictMulx384.stubs.labels "mulx384" Dumps.avx2384 1 = false := by short StrictMulx384.prog

end NistP.Small.X86.StubCalls
