import NistP.Small.Dump.Data
import NistP.Small.Served.A64Base
import NistP.Small.Routine.Serves
import NistP.Small.RoutineA64.Sound
import NistP.Small.Check.ExtraUnits
/-! # The further programs do not read CHOICE -/
namespace NistP.Small.Extra
open Isa

def dumps : List Dump := [Dumps.avx2384, Dumps.avx2521, Dumps.ifma128384, Dumps.ifma128521, Dumps.ifma384, Dumps.ifma521, Dumps.mulx384, Dumps.mulx521, Dumps.neon384, Dumps.neon521, Dumps.sve384, Dumps.sve521, Dumps.words384]

/-- ON_CURVE, ONCE_COMB and the programs of fastp_extend; END 1 alone; the run on eight digests of n bytes -/
def unrouted (D : Dump) : List (List ℕ) :=
  ([9, 10, 38, 39, 44, 45, 61] ++ extraSecrets ++ extraLong).map (fun i => (D.run i).prog) ++ [256] :: (List.range 66).map fun n => ((D.strided n).run 98).prog

theorem unrouted_ok : ∀ D ∈ dumps, (unrouted D).all (fun prog => !X86.routed { prog, consts := [] } && !Run.asksChoice { prog, consts := [] }) = true := by kernel_decide

theorem unrouted_elim {D} (hD : D ∈ dumps) {r : Run} (h : r.prog ∈ unrouted D) : X86.routed r = false ∧ r.asksChoice = false := by
  have := List.all_eq_true.1 (unrouted_ok D hD) _ h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  exact ⟨by rw [← this.1]; rfl, by rw [← this.2]; rfl⟩

/-- STATUS: the calls of these programs do not ask for the word CHOICE, whatever the constants are. -/
theorem unchosen : ∀ D ∈ dumps, ∀ r : Run, r.prog ∈ unrouted D → ∀ p F G, ∀ e ∈ (X86.call p F r).consts ++ (A64.call p G r).consts, e.1 ≠ 169 := by
  intro D hD r h p F G x hx
  obtain ⟨a, b⟩ := unrouted_elim hD h
  rcases List.mem_append.1 hx with h | h <;> have := (List.mem_filter.1 h).2
  · simp [a] at this; exact this.2
  · simp [A64.unasked, b] at this; exact this.2.2

theorem plain : ∀ D ∈ dumps, D.has 2 = false ∧ D.has 3 = false ∧ D.has 6 = false := by kernel_decide

section
variable [Routines] {env : Isa.Core.Env} {p : Isa.Core.Program} {A : NistP.Small.Abi} {C : Curve} {R : C.S} {X : Format C.p} {D : Dump} (hD : D ∈ dumps) {i : ℕ} (hi : i ∈ extraSecrets ++ extraLong) (c : ℕ)
include hD hi

omit [Routines] in
theorem further : i ∉ (D.chosen c).own ∧ i < 100 ∧ X86.routed (D.run i) = false ∧ (D.run i).asksChoice = false := by
  have b : 20 ≤ i ∧ i < 100 := by revert i; decide
  refine ⟨fun h => ?_, b.2, unrouted_elim hD (List.mem_append_left _ (List.mem_map_of_mem (by rw [List.append_assoc]; exact List.mem_append_right _ hi)))⟩
  unfold Dump.own at h; split_ifs at h <;> simp at h <;> omega

/-- STATUS: on x86-64 a further run serves under every word CHOICE as it does without routines. -/
theorem chosen_x86 {F v} (h : Serves env p A (X86.call p F) C (D.paced v) R X i) : Serves env p A (X86.call p F) C ((D.chosen c).paced v) R X i := by
  obtain ⟨o, lt, a, -⟩ := further hD hi c
  rw [X86.Routine.paced_chosen]
  exact Serves.chosen (plain D hD) o (by rw [run_paced]; exact X86.Routine.call_chosen (D := D.paced v) (by rw [Dump.runOf, if_pos lt]; exact a) c) h

/-- STATUS: the same on AArch64. -/
theorem chosen_a64 {F cpu pace} (h : Serves env p A (A64.call p F) C (A64.forCpu D cpu pace) R X i) : Serves env p A (A64.call p F) C (A64.forCpu (D.chosen c) cpu pace) R X i := by
  obtain ⟨o, lt, -, a⟩ := further hD hi c
  have r : (A64.forCpu D cpu pace).runOf i = { D.run i with consts := (A64.forCpu D cpu pace).constants.zipIdx.map (·.swap) } := by rw [Dump.runOf, if_pos lt]; exact A64.run_with ..
  rw [A64.forCpu, A64.Routed.mode_chosen]
  exact h.chosen (plain D hD) o (A64.Routed.call_chosen (by rw [show (A64.inMode D _ cpu pace).runOf i = _ from r]; exact a) (by rw [show (A64.inMode D _ cpu pace).runOf i = _ from r]; rfl))
end

end NistP.Small.Extra
