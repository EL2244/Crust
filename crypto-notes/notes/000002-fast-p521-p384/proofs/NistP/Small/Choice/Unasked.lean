import NistP.Small.Prep.Fields
import NistP.Small.Prep.Joined
/-! # Without routines no call reads CHOICE -/
namespace NistP.Small.Text.Choice
set_option maxRecDepth 100000

def unrouted (D : Dump) : Bool := D.numbers.all fun i => !X86.routed { prog := (D.runOf i).prog, consts := [] } && !Run.asksChoice { prog := (D.runOf i).prog, consts := [] }

/-- STATUS: the calls of the programs without routines do not ask for the word CHOICE, whatever the constants are. -/
theorem unasked : ∀ D ∈ Prep.dumps, ∀ i ∈ D.numbers, ∀ r : Run, r.prog = (D.runOf i).prog → ∀ p F G, ∀ e ∈ (X86.call p F r).consts ++ (A64.call p G r).consts, e.1 ≠ 169 := by
  have k := List.all_eq_true.1 (show Prep.dumps.all unrouted by kernel_decide)
  intro D hD i hi r e p F G x hx
  have := List.all_eq_true.1 (k D hD) i hi
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  have a : X86.routed r = false := by rw [← this.1, ← e]; rfl
  have b : r.asksChoice = false := by rw [← this.2, ← e]; rfl
  rcases List.mem_append.1 hx with h | h <;> have := (List.mem_filter.1 h).2
  · simp [a] at this; exact this.2
  · simp [A64.unasked, b] at this; exact this.2.2

end NistP.Small.Text.Choice
