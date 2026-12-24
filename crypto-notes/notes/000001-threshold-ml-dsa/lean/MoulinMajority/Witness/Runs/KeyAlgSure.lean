import MoulinMajority.Witness.Runs.WalkSure
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset MoulinMajority.Find
variable {v : Dealt}

attribute [local irreducible] keygenProgram in
theorem making_sure' (r : Moulin.Proof.Row) (e : ℕ → Affine)
    (hb : ∀ c < 6, ∀ j < 44, read v (bit (e (30720 + 44 * c + j))) = 0) (ha : ∀ j < 5632, v true (33 + j) ≠ 0) :
    SureW v (fun _ => True) (keygenProgram r (cell true) e) :=
  making_sure r e hb ha
end MoulinMajority.Witness
