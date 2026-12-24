import NistP.Small.Prep.Fields
import NistP.Small.Prep.Joined
/-! # The comb writers do not read CHOICE -/
namespace NistP.Small.Prep

/-- STATUS: the calls of the comb writers and of END 1 alone do not ask for the word CHOICE, whatever the constants are. -/
theorem unchosen : ∀ D ∈ dumps, ∀ l p F G, ∀ prog ∈ [256] :: [0, 1, 3].flatMap fun i => (D.pieces i).map (·.1), ∀ r : Run, r.prog = prog → r.consts = l →
    ∀ e ∈ (X86.call p F r).consts ++ (A64.call p G r).consts, e.1 ≠ 169 := by
  have k : ∀ D ∈ dumps, ([256] :: [0, 1, 3].flatMap fun i => (D.pieces i).map (·.1)).all (fun prog => !X86.routed { prog, consts := [] } && !Run.asksChoice { prog, consts := [] }) = true := by kernel_decide
  intro D hD l p F G prog hp r e _ x hx
  have := List.all_eq_true.1 (k D hD) prog hp
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  have a : X86.routed r = false := by rw [← this.1, ← e]; rfl
  have b : r.asksChoice = false := by rw [← this.2, ← e]; rfl
  rcases List.mem_append.1 hx with h | h <;> have := (List.mem_filter.1 h).2
  · simp [a] at this; exact this.2
  · simp [A64.unasked, b] at this; exact this.2.2

end NistP.Small.Prep
