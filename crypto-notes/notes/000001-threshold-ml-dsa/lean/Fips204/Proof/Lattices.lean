import Fips204.Statement.Lattices
import Common.Ladder.Proof.Stock
import Common.Tools.Calls
/-! # The join of the two steps -/
noncomputable section
namespace Fips204
open Common Common.Ladder

theorem toIdeal_counts {G b qH qS} {B : RealForger} (h : ∀ k, (B k).Calls (·.isLeft) qH ∧ (B k).Calls (·.isRight) qS) :
    (ideal G b B).Counts qH qS := fun k => by
  refine ⟨Prog.Calls.map (one_mul qH ▸ Prog.Calls.via (k := 1) ?_ (h _).1),
    Prog.Calls.map (one_mul qS ▸ Prog.Calls.via (k := 1) ?_ (h _).2)⟩
  · rintro (y | m)
    · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    · exact ⟨le_rfl, fun _ => trivial⟩
  · rintro (y | m)
    · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    · exact ⟨le_rfl, fun _ => trivial⟩
theorem join {r x n m c d l e : ℝ} (h : r ≤ x + l) (h' : x ≤ n + d + e) (h'' : n ≤ m + c) : r ≤ m + c + e + l + d := by
  linarith
theorem fromLattices_of (back : DerivedBack) : FromLattices := fun G b qH qS B h1 h2 h3 hB => by
  obtain ⟨e, s, n⟩ := anyMatrix Bytes (fun _ => Tail) tails (matrixLaw G b) Stock.key b.tries qH qS (ideal G b B)
    Ladder.key_short (toIdeal_counts hB)
  have e' := (back false true G b qH qS B h1 h2 h3 hB).1
  have s' := (back true true G b qH qS B h1 h2 h3 hB).1
  rw [if_neg Bool.false_ne_true] at e'
  rw [if_pos rfl] at s'
  exact ⟨e'.trans (add_le_add_left (e.trans (add_le_add_left n _)) _), join s' s n⟩
end Fips204
