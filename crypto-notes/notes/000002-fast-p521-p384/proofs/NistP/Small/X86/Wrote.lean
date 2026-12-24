import NistP.Small.X86.Ran
/-! # The calls on secrets run, and status and output are those that they leave -/
namespace NistP.Small.X86.Ran
variable [Routines]
open Isa Isa.Core Isa.X86 Isa.Sym Met
set_option maxRecDepth 100000
set_option Elab.async false

/-- As Runs, and the bytes at out are the words of the results after the status. -/
def Leaves (C : Curve) (X : Format C.p) (F : Field) (D : Dump) : Prop := ∀ v < 16, ∀ i ∈ secrets, ∀ x r u, let g := call machine F ((D.paced v).run i)
  ∃ n s tr z, Isa.Core.run (envAt machine) n u (stateAt machine g x r) = some (s, tr) ∧ s.rip = x.getD g.nArg 0 ∧ s.reg 0 = z.getD 0 0 ∧
    (∀ o < g.out, s.mem (addr spot (machine.data.length + 6) o) = byteOf [z.getD (o / 8 + 1) 0] (o % 8)) ∧ 0 < g.out ∧ Promise C (D.paced v) X i x z

theorem Leaves.of {C X F D} (k : fine F D) (pos : secrets.all fun i => 0 < (D.run i).out) (h : ∀ {env}, Loaded env machine → ∀ v < 16, ∀ i ∈ secrets, Keeps env machine C X F (D.paced v) i) : Leaves C X F D := by
  intro v hv i hi x r u g
  have := List.all_eq_true.1 (List.all_eq_true.1 k v (List.mem_range.2 hv)) i hi
  simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at this
  obtain ⟨⟨⟨md, se⟩, no⟩, len⟩ := this
  have po : 0 < g.out := by simp only [g, Dump.run_paced]; exact of_decide_eq_true (List.all_eq_true.1 pos i hi)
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
  obtain ⟨n, s, -, tr, a, -, b, -, -, ⟨z, c', d⟩, -⟩ := h spot x x _ _ u u (L _) (L _) P P rfl rfl fun _ _ => rfl
  refine ⟨n, s, tr, z, a, b, d (.reg 0, 0) (.head _), fun j hj => ?_, po, c'⟩
  have lt : j / 8 < cellsOf g.out := by unfold cellsOf; omega
  obtain ⟨w, e, q⟩ := d (.cell (machine.data.length + 6) (j / 8), j / 8 + 1) (List.mem_zipIdx_iff_getElem?.2 (by
    simp only [Call.outs, List.cons_append, List.getElem?_cons_succ]
    rw [List.getElem?_append_left (by rw [List.length_map, List.length_range]; exact lt), List.getElem?_map, List.getElem?_range lt]; rfl))
  simp only [Call.opens, Bool.and_eq_true, beq_iff_eq] at o
  have m : (⟨machine.data.length + 6, 0, g.out, true⟩ : Region) ∈ c.all machine := List.mem_append_right _ (by
    rw [o.1.1.1.2]; exact List.mem_filter.2 ⟨.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))), decide_eq_true po⟩)
  have := q _ m (j % 8) (Nat.mod_lt _ (by decide)) ⟨rfl, Nat.zero_le _, by rw [Nat.div_add_mod]; exact hj⟩
  rw [Nat.div_add_mod] at this
  exact this.trans (congrArg (byteOf [·] (j % 8)) e)

/-- STATUS: witness: the calls on secrets run in each field, and what they leave in rax and at out keeps the promise. -/
theorem wrote : Leaves P384 formatIfma384 (field "ifma384") Dumps.ifma384 ∧ Leaves P521 formatIfma521 (field "ifma521") Dumps.ifma521 ∧ Leaves P384 Avx2.format384 (field "avx2384") Dumps.avx2384 ∧
    Leaves P521 formatAvx2521 (field "avx2521") Dumps.avx2521 ∧ Leaves P384 formatMulx384 (field "mulx384") Dumps.mulx384 ∧ Leaves P521 formatMulx521 (field "mulx521") Dumps.mulx521 ∧
    Leaves P384 formatIfma384 (field "ifma128384") Dumps.ifma128384 ∧ Leaves P521 formatIfma521 (field "ifma128521") Dumps.ifma128521 :=
  ⟨.of fine_ifma384 (by kernel_decide) secret_ifma384, .of fine_ifma521 (by kernel_decide) secret_ifma521, .of fine_avx2384 (by kernel_decide) secret_avx2384, .of fine_avx2521 (by kernel_decide) secret_avx2521,
    .of fine_mulx384 (by kernel_decide) secret_mulx384, .of fine_mulx521 (by kernel_decide) secret_mulx521, .of fine_ifma128384 (by kernel_decide) secret_ifma128384, .of fine_ifma128521 (by kernel_decide) secret_ifma128521⟩
end NistP.Small.X86.Ran
