import NistP.Small.Served.JoinedAt
import NistP.Small.Check.Pace
import NistP.Small.Check.X86Call
import NistP.Small.Check.A64
/-! # Steps of the joins -/
namespace NistP.Small.Text
open Isa Isa.Core Isa.X86

/-- The call asks for no constant of free, and keeps PACE or asks for it. -/
def Leaves.free (call : Run → Call) (free : List ℕ) : Prop := ∀ r, (∀ e ∈ (call r).consts, e ∈ r.consts ∧ e.1 ∉ free) ∧ (119 ∈ free → 119 ∈ (call r).keeps)
theorem free_x86 {p f free} (h : free = if (X86.field f).ifma then [109, 129] else [109, 119, 129]) : Leaves.free (X86.call p (X86.field f)) free := fun r =>
  h ▸ ⟨fun e m => ⟨(List.mem_filter.1 m).1, by have := (List.mem_filter.1 m).2; revert this; cases (X86.field f).ifma <;> simp <;> tauto⟩, by unfold X86.call; cases (X86.field f).ifma <;> simp⟩

theorem free_a64 {p F} : Leaves.free (A64.call p F) [109, 119] := fun r =>
  ⟨fun e m => ⟨(List.mem_filter.1 m).1, by have := (List.mem_filter.1 m).2; revert this; simp [A64.unasked]; tauto⟩, fun _ => .tail _ (.head _)⟩

theorem pacesOf_ne (i) : pacesOf i ≠ [] := by unfold pacesOf; split <;> simp

theorem paced_runs {D : Dump} {S : ℕ → ℕ → Prop} (a : ∀ v < 16, ∀ i ∈ D.numbers, S v i) (b : ∀ v ∈ pacesOf 2, S v 2) (c : ∀ v ∈ pacesOf 2, ∀ n ≤ D.form.size, S v (100 + n)) :
    ∀ i ∈ D.numbers, ∀ v ∈ pacesOf i, S v i := fun i hi v hv => by
  by_cases h : i = 2 ∨ 99 ≤ i
  · replace hv : v ∈ pacesOf 2 := by simpa only [pacesOf, h, if_true, true_or] using hv
    rcases h with rfl | h
    · exact b v hv
    · simp only [Dump.numbers, List.mem_append, List.mem_range, List.mem_range'_1, List.mem_cons, List.not_mem_nil] at hi
      obtain ⟨n, rfl⟩ : ∃ n, i = 100 + n := ⟨i - 100, by omega⟩
      exact c v hv n (by omega)
  · exact a v (by simpa only [pacesOf, h, if_false, List.mem_range] using hv) i hi

end NistP.Small.Text
