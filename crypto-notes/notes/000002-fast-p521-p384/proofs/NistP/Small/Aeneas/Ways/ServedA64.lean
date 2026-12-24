import NistP.Small.Aeneas.Ways.Works
import NistP.Small.Aeneas.Join.Served
import NistP.Small.Aeneas.Ways.Join.Sve384
import NistP.Small.Aeneas.Ways.Join.Words384
import NistP.Small.Aeneas.Ways.Join.Neon384
import NistP.Small.Aeneas.Ways.Join.Sve521
import NistP.Small.Aeneas.Ways.Join.Neon521
/-! # The build for AArch64 under the methods -/
namespace NistP.Small.Aeneas.Join
open _root_.Aeneas _root_.Aeneas.Std fastp Isa Isa.Core Isa.X86
set_option maxRecDepth 20000
set_option exponentiation.threshold 700
variable {env : Isa.Core.Env}

/-- STATUS: under each method from 1 to 10 the build for AArch64 works as in `crate_a64`, on the stack that needs no routines. -/
theorem method_a64 (o : arch.offered.val = 2052) (hl : Loaded env A64.machine) (cpu) {m} (h : 0 < m ∧ m ≤ 10)
    (ext : ∀ x ∈ kinds64, Chosen cpu x.2.2 → Extern env A64.machine abis (entry64 A64.machine x.2.1) (stack64 0) (arch.assembly.machine x.2.2)) : WorksWith cpu m := by
  simp only [kinds64, List.forall_mem_cons, Chosen] at ext
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := ext
  have no (i) (h : Nat.testBit 2052 i = false) : (cpu.val &&& arch.offered.val).testBit i = false := by rw [o, Nat.testBit_and, h, Bool.and_false]
  refine works_with h ?_ ?_ <;> revert e1 e2 e3 e4 e5 <;> simp only [at384, at521, kind384, kind521, chosen, no 0 rfl, no 1 rfl, Bool.false_eq_true, if_true, if_false] <;> split_ifs <;> intro e1 e2 e3 e4 e5 <;>
    first | exact ways_sve384 hl _ (e1 (.inl rfl)) | exact ways_words384 hl _ (e2 (.inl rfl)) | exact ways_neon384 hl _ (e3 (.inl rfl)) | exact fun _ _ a => absurd rfl a
          | exact ways_sve521 hl _ (e4 (.inr rfl)) | exact ways_neon521 hl _ (e5 (.inr rfl)) | exact fun _ _ _ a => absurd rfl a

end NistP.Small.Aeneas.Join
