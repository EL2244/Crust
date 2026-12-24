import NistP.Small.Across.Left
import NistP.Kernel.All
/-! # The dumps pass the checks of the crossing -/
namespace NistP.Small.Across
open Isa
set_option maxRecDepth 100000
variable {D : Dump}

/-- The programs S are on secrets; those of P have no output; only signing (2) among them meets PAIRED. -/
def kinds (S P : List ℕ) (D : Dump) : Bool := D.numbers.all fun i => 100 ≤ i || (S.contains i && (D.run i).secret || P.contains i && (D.run i).out == 0) && (i == 2 || !paired (D.run i))
/-- No routine is chosen. -/
def unchosen (D : Dump) : Bool := D.constants[169]? == some 0

theorem kinds_with {S P} (h : kinds S P D) (l) : kinds S P { D with constants := l } := by simpa only [kinds, Dump.numbers, paired, Text.run_with D l] using h

theorem kinds_elim {S P} (h : kinds S P D) (v) {i} (hi : i ∈ D.numbers) (lt : i < 100) :
    (i ∈ S ∧ ((D.paced v).run i).secret = true ∨ i ∈ P ∧ ((D.paced v).run i).out = 0) ∧ (i = 2 ∨ paired (D.runOf i) = false) := by
  have := List.all_eq_true.1 h i hi
  rw [Dump.run_paced, Dump.runOf, if_pos lt]
  simpa [Nat.not_le.2 lt] using this

theorem digest_of {i} (hi : i ∈ D.numbers) (lt : ¬ i < 100) : ∃ n ≤ D.form.size, i = 100 + n := by
  simp only [Dump.numbers, List.mem_append, List.mem_range, List.mem_range'_1, List.mem_cons, List.not_mem_nil] at hi
  exact ⟨i - 100, by omega, by omega⟩

theorem low_le {r v} (h : v ∈ Paces.low.of r) : v ∈ pacesOf 2 := by
  replace h : v ∈ pacesOf (if paired r then 2 else 0) := h
  split at h <;> [exact h; (revert v; decide)]
theorem low_lt {r v} (e : paired r = false) (h : v ∈ Paces.low.of r) : v < 16 := by
  replace h : v ∈ pacesOf (if paired r then 2 else 0) := h
  rw [e] at h; revert v; decide

theorem lookup_filter {l : List (ℕ × ℕ)} {k z q} (h : ∀ e ∈ l, e.1 = k → e.2 = z) : ((l.filter q).lookup k).getD z = z := by
  cases e : (l.filter q).lookup k with
  | none => rfl
  | some v => exact h _ (List.mem_filter.1 (Aeneas.Join.lookup_mem e)).1 rfl

/-- Word 169 of the constants that a call asks for -/
theorem unchosen_elim (h : unchosen D) {l : List ℕ} (e : l[169]? = D.constants[169]?) {q} : (((l.zipIdx.map (·.swap)).filter q).lookup 169).getD 0 = 0 := lookup_filter fun x hx k => by
  obtain ⟨⟨v, j⟩, m, rfl⟩ := List.mem_map.1 hx
  cases (k : j = 169)
  have := List.mem_zipIdx_iff_getElem?.1 m
  rw [e, beq_iff_eq.1 h] at this
  exact (Option.some.inj this).symm

theorem sound_with [Paces] (h : sound D) {l} (e : l.length = D.constants.length) : sound { D with constants := l } := by
  have r (i) : Dump.runOf { D with constants := l } i = { D.runOf i with consts := l.zipIdx.map (·.swap) } := by unfold Dump.runOf; split <;> [exact Text.run_with ..; rfl]
  simp only [sound, Bool.and_eq_true] at h ⊢
  refine ⟨⟨⟨?_, e ▸ h.1.1.2⟩, e ▸ h.1.2⟩, ?_⟩
  · simpa only [fits, reach, Dump.numbers, Dump.wantOf, Dump.refusing, Dump.runOf, Text.run_with D l, digestRun, Run.results, apply_ite Run.out, apply_ite Run.memOut] using h.1.1.1
  simpa only [r, shallow, reach, Dump.numbers, Dump.givenOf, Dump.wantOf, Dump.refusing, Text.run_with D l, Run.nArg, Run.in1At, Run.in0At, Run.tableAt] using h.2

end NistP.Small.Across
