import Rime.Mldsa87.Proof.Figures.NumSpec
/-! # The stamped form: the rows at each cap on the length of a message

Sign refuses a message of more than most bytes, and the table sets most to 2^16. The specification has no such cap.
The numbered claims hold at each row of the table with any value of most. -/
namespace Rime.Mldsa87.Num
/-- The same row and figures, with m as the cap on the length of a message. -/
def Sheet.upTo (e : Sheet) (m : ℕ) : Sheet := { e with row := { e.row with most := m } }
/-- A row of the table, with any cap on the length of a message. -/
def Listed (e : Sheet) : Prop := ∃ e₀ ∈ table, ∃ m, e = e₀.upTo m
theorem Listed.of {P : Sheet → Prop} (h : ∀ e ∈ table, P e) (k : ∀ e m, P e → P (e.upTo m)) : ∀ e, Listed e → P e :=
  fun _ ⟨e, he, m, a⟩ => a ▸ k e m (h e he)
end Rime.Mldsa87.Num
