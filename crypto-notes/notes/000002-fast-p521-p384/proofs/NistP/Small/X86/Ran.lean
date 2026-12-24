import NistP.Small.X86.SecretIfma384
import NistP.Small.X86.SecretIfma521
import NistP.Small.X86.SecretIfma128384
import NistP.Small.X86.SecretIfma128521
import NistP.Small.X86.SecretAvx2384
import NistP.Small.X86.SecretAvx2521
import NistP.Small.X86.SecretMulx384
import NistP.Small.X86.SecretMulx521
import NistP.Small.X86.Met
/-! # The calls on secrets run -/
namespace NistP.Small.X86.Ran
open Isa Isa.Core Isa.X86 Met
set_option maxRecDepth 100000
set_option Elab.async false

/-- From a state that meets the premises, with any words x in tables, inputs and memory, the call runs to its return address, and its results keep the promise. -/
def Runs (C : Curve) (X : Format C.p) (F : Field) (D : Dump) : Prop := ∀ v < 16, ∀ i ∈ secrets, ∀ x r u, let g := call machine F ((D.paced v).run i)
  ∃ n s tr z, Isa.Core.run (envAt machine) n u (stateAt machine g x r) = some (s, tr) ∧ s.rip = x.getD g.nArg 0 ∧ s.reg 0 = z.getD 0 0 ∧ Promise C (D.paced v) X i x z

def fine (F : Field) (D : Dump) : Bool := (List.range 16).all fun v => secrets.all fun i => let g := call machine F ((D.paced v).run i)
  moderate machine g && g.secret && g.memOut.isEmpty && D.constants.length ≤ fieldAt

theorem Runs.of {C X F D} (k : fine F D) (h : ∀ {env}, Loaded env machine → ∀ v < 16, ∀ i ∈ secrets, Keeps env machine C X F (D.paced v) i) : Runs C X F D := by
  intro v hv i hi x r u g
  have := List.all_eq_true.1 (List.all_eq_true.1 k v (List.mem_range.2 hv)) i hi
  simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at this
  obtain ⟨⟨⟨md, se⟩, no⟩, len⟩ := this
  have h := h (Met.loaded md) v hv i hi
  rw [Keeps, ite_eq_left (show ((D.paced v).run i).secret = true from se)] at h
  obtain ⟨c, o, h⟩ := h.two no (by
    rw [Dump.run_paced]
    intro k m
    obtain ⟨e, m1, rfl⟩ := List.mem_map.1 m
    obtain ⟨a, m2, rfl⟩ := List.mem_map.1 (List.mem_filter.1 m1).1
    have := (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 m2)).1
    simp only [Dump.paced, List.length_set] at this
    exact lt_of_lt_of_le this len)
  obtain ⟨-, L, -, P⟩ := premises md o x r
  obtain ⟨n, s, -, tr, a, -, b, -, -, ⟨z, c, d⟩, -⟩ := h spot x x _ _ u u (L _) (L _) P P rfl rfl fun _ _ => rfl
  exact ⟨n, s, tr, z, a, b, d (.reg 0, 0) (.head _), c⟩

theorem fine_ifma384 : fine (field "ifma384") Dumps.ifma384 = true := by decide +kernel
theorem fine_ifma521 : fine (field "ifma521") Dumps.ifma521 = true := by decide +kernel
theorem fine_avx2384 : fine (field "avx2384") Dumps.avx2384 = true := by decide +kernel
theorem fine_avx2521 : fine (field "avx2521") Dumps.avx2521 = true := by decide +kernel
theorem fine_mulx384 : fine (field "mulx384") Dumps.mulx384 = true := by decide +kernel
theorem fine_mulx521 : fine (field "mulx521") Dumps.mulx521 = true := by decide +kernel
theorem fine_ifma128384 : fine (field "ifma128384") Dumps.ifma128384 = true := by decide +kernel
theorem fine_ifma128521 : fine (field "ifma128521") Dumps.ifma128521 = true := by decide +kernel

/-- STATUS: witness: the calls on secrets run, in each field. -/
theorem ran : Runs P384 formatIfma384 (field "ifma384") Dumps.ifma384 ∧ Runs P521 formatIfma521 (field "ifma521") Dumps.ifma521 ∧ Runs P384 Avx2.format384 (field "avx2384") Dumps.avx2384 ∧
    Runs P521 formatAvx2521 (field "avx2521") Dumps.avx2521 ∧ Runs P384 formatMulx384 (field "mulx384") Dumps.mulx384 ∧ Runs P521 formatMulx521 (field "mulx521") Dumps.mulx521 ∧
    Runs P384 formatIfma384 (field "ifma128384") Dumps.ifma128384 ∧ Runs P521 formatIfma521 (field "ifma128521") Dumps.ifma128521 :=
  ⟨.of fine_ifma384 secret_ifma384, .of fine_ifma521 secret_ifma521, .of fine_avx2384 secret_avx2384, .of fine_avx2521 secret_avx2521,
    .of fine_mulx384 secret_mulx384, .of fine_mulx521 secret_mulx521, .of fine_ifma128384 secret_ifma128384, .of fine_ifma128521 secret_ifma128521⟩
end NistP.Small.X86.Ran
