import NistP.Small.Extra.Unchosen
/-! # The other programs that the further calls run under any CHOICE -/
namespace NistP.Small.Extra
open Isa

/-- ONCE_KEY and ONCE_DIGITS (check_claim), ON_CURVE and ONCE_COMB, and the programs with an output -/
def besides : List ℕ := [6, 11, 9, 10] ++ extraOutputs

theorem besides_ok : ∀ D ∈ dumps, besides.all (fun i => !X86.routed { prog := (D.run i).prog, consts := [] } && !Run.asksChoice { prog := (D.run i).prog, consts := [] }) = true := by kernel_decide

/-- The tests see a program that calls a routine. -/
theorem routed_seen : (X86.routed ((Dumps.mulx384.chosen 65536).run 0) && ((Dumps.neon384.chosen 65536).run 0).asksChoice) = true := by kernel_decide

theorem besides_elim {D} (hD : D ∈ dumps) {i} (hi : i ∈ besides) {r : Run} (h : r.prog = (D.run i).prog) : X86.routed r = false ∧ r.asksChoice = false := by
  have := List.all_eq_true.1 (besides_ok D hD) _ hi
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← h] at this
  exact ⟨by rw [← this.1]; rfl, by rw [← this.2]; rfl⟩

/-- STATUS: their calls do not ask for the word CHOICE, whatever the constants are. -/
theorem unchosen_besides : ∀ D ∈ dumps, ∀ i ∈ besides, ∀ r : Run, r.prog = (D.run i).prog → ∀ p F G, ∀ e ∈ (X86.call p F r).consts ++ (A64.call p G r).consts, e.1 ≠ 169 := by
  intro D hD i hi r h p F G x hx
  obtain ⟨a, b⟩ := besides_elim hD hi h
  rcases List.mem_append.1 hx with h | h <;> have := (List.mem_filter.1 h).2
  · simp [a] at this; exact this.2
  · simp [A64.unasked, b] at this; exact this.2.2

section
variable [Routines] {env : Isa.Core.Env} {p : Isa.Core.Program} {A : NistP.Small.Abi} {C : Curve} {R : C.S} {X : Format C.p} {D : Dump} (hD : D ∈ dumps) {i : ℕ} (hi : i ∈ besides) (c : ℕ)
include hD hi

omit [Routines] hD in
theorem besides_left : i ∉ (D.chosen c).own ∧ i < 100 := by
  have b : i ∈ [6, 9, 10, 11] ∨ 20 ≤ i ∧ i < 100 := by revert i; decide
  refine ⟨fun h => ?_, by simp at b; omega⟩
  unfold Dump.own at h; split_ifs at h <;> simp at h b <;> omega

/-- STATUS: on x86-64 such a run serves under every word CHOICE as it does without routines. -/
theorem besides_x86 {F v} (h : Serves env p A (X86.call p F) C (D.paced v) R X i) : Serves env p A (X86.call p F) C ((D.chosen c).paced v) R X i := by
  obtain ⟨o, lt⟩ := besides_left (D := D) hi c
  rw [X86.Routine.paced_chosen]
  exact Serves.chosen (plain D hD) o (by rw [run_paced]; exact X86.Routine.call_chosen (D := D.paced v) (by rw [Dump.runOf, if_pos lt]; exact (besides_elim hD hi rfl).1) c) h

/-- STATUS: the same on AArch64. -/
theorem besides_a64 {F cpu pace} (h : Serves env p A (A64.call p F) C (A64.forCpu D cpu pace) R X i) : Serves env p A (A64.call p F) C (A64.forCpu (D.chosen c) cpu pace) R X i := by
  obtain ⟨o, lt⟩ := besides_left (D := D) hi c
  have a := (besides_elim hD hi rfl).2
  have r : (A64.forCpu D cpu pace).runOf i = { D.run i with consts := (A64.forCpu D cpu pace).constants.zipIdx.map (·.swap) } := by rw [Dump.runOf, if_pos lt]; exact A64.run_with ..
  rw [A64.forCpu, A64.Routed.mode_chosen]
  exact h.chosen (plain D hD) o (A64.Routed.call_chosen (by rw [show (A64.inMode D _ cpu pace).runOf i = _ from r]; exact a) (by rw [show (A64.inMode D _ cpu pace).runOf i = _ from r]; rfl))
end

end NistP.Small.Extra
