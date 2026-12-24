import NistP.Small.Check.Flat
import NistP.Small.Step.Start
/-! # Curve::new on given values -/
namespace NistP.Small.Rust
open NistP.Edge NistP.Small.Taint

def newWords : ℕ := ownWords + 1 + storeWords
/-- The call of Rust.maker ends, and its results begin with the words l. -/
def New (P : Program) (l : List ℕ) : Prop := ∃ m seen,
  Runs P Far.none.outside "fastp_new" [.ptr ⟨P.data.length, 0, 8 * newWords, 0⟩] (laidOut P [⟨.replicate (8 * newWords) .unset, true, 8, none⟩]) (.int 0) m seen ∧
    ∀ j < l.length, Edge.decode (m.read ⟨P.data.length, 0, 8 * newWords, 8 * j⟩ 8) = some (.int (l.getD j 0))

theorem new {P l} (c : Step.Walks P [⟨.ends .none 0 l, "fastp_new", [.ptr ⟨P.data.length, 0, 8 * newWords, 0⟩], [.unset (8 * newWords)]⟩]) : New P l :=
  let ⟨m, seen, r, h⟩ := c.runs (.head _) rfl; ⟨m, seen, r, fun j hj => h j hj _ _⟩

end NistP.Small.Rust
