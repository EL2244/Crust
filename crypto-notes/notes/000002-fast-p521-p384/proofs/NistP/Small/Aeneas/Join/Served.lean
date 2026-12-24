import NistP.Small.Aeneas.Main
import NistP.Small.Aeneas.Join.ServedX86
import NistP.Small.Aeneas.Join.ServedA64
/-! # The builds with assembly -/
namespace NistP.Small.Aeneas.Join
open _root_.Aeneas _root_.Aeneas.Std fastp Isa Isa.Core Isa.X86
set_option maxRecDepth 20000
set_option exponentiation.threshold 700
variable {env : Isa.Core.Env}

/-- The fields that cpu chooses. -/
def Chosen (cpu : system.Cpu) (k : field.Kind) : Prop := k = (at384 cpu).f.kind ∨ k = (at521 cpu).f.kind

/-- STATUS: the build for x86-64 works with every set of routines, if the text is loaded and each call of a chosen field is a run of the model; with routines (TUNED), AVX2 on P-384 also calls the machine for public numbers. -/
theorem crate_x86 (o : arch.offered.val = 35) (hl : Loaded env X86.machine) (cpu)
    (ext : ∀ x ∈ kinds86, Chosen cpu x.2 ∨ x.2 = .Open384 ∧ Chosen cpu .Avx2384 ∧ cpu.val.testBit 16 → Extern env X86.machine [sysV] (entry86 X86.machine x.1) (stack86 cpu.val) (arch.assembly.machine x.2)) : Works cpu := by
  simp only [kinds86, List.forall_mem_cons, Chosen] at ext
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, -⟩ := ext
  have two : (cpu.val &&& arch.offered.val).testBit 2 = false := by rw [o, Nat.testBit_and, show Nat.testBit 35 2 = false by decide, Bool.and_false]
  refine ⟨crate384 cpu ?_, crate521 cpu ?_⟩ <;> revert e1 e2 e3 e4 e5 e6 e7 e8 e9 <;> simp only [at384, at521, kind384, kind521, chosen, two, Bool.false_eq_true, if_true, if_false] <;> split_ifs <;> intro e1 e2 e3 e4 e5 e6 e7 e8 e9
  exacts [served_ifma128384 hl _ (e2 (.inl (.inl rfl))), served_ifma384 hl _ (e1 (.inl (.inl rfl))), served_avx2384 hl _ (e3 (.inl (.inl rfl))) (fun t => e9 (.inr ⟨trivial, .inl rfl, t⟩)), served_mulx384 hl _ (e4 (.inl (.inl rfl))), fun a => absurd rfl a,
    served_ifma128521 hl _ (e6 (.inl (.inr rfl))), served_ifma521 hl _ (e5 (.inl (.inr rfl))), served_avx2521 hl _ (e7 (.inl (.inr rfl))), served_mulx521 hl _ (e8 (.inl (.inr rfl))), fun _ a => absurd rfl a]

/-- STATUS: the same for AArch64, with either DIT of the caller in each call. -/
theorem crate_a64 (o : arch.offered.val = 2052) (hl : Loaded env A64.machine) (cpu)
    (ext : ∀ x ∈ kinds64, Chosen cpu x.2.2 → Extern env A64.machine abis (entry64 A64.machine x.2.1) (stack64 cpu.val) (arch.assembly.machine x.2.2)) : Works cpu := by
  simp only [kinds64, List.forall_mem_cons, Chosen] at ext
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := ext
  have no (i) (h : Nat.testBit 2052 i = false) : (cpu.val &&& arch.offered.val).testBit i = false := by rw [o, Nat.testBit_and, h, Bool.and_false]
  refine ⟨crate384 cpu ?_, crate521 cpu ?_⟩ <;> revert e1 e2 e3 e4 e5 <;> simp only [at384, at521, kind384, kind521, chosen, no 0 rfl, no 1 rfl, Bool.false_eq_true, if_true, if_false] <;> split_ifs <;> intro e1 e2 e3 e4 e5 <;>
    first | exact served_sve384 hl _ (e1 (.inl rfl)) | exact served_words384 hl _ (e2 (.inl rfl)) | exact served_neon384 hl _ (Bool.eq_false_iff.2 ‹_›) (e3 (.inl rfl)) | exact fun a => absurd rfl a
          | exact served_sve521 hl _ (e4 (.inr rfl)) | exact served_neon521 hl _ (e5 (.inr rfl)) | exact fun _ a => absurd rfl a

end NistP.Small.Aeneas.Join
