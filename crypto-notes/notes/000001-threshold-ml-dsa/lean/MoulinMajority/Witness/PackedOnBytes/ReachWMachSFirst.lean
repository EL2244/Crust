import MoulinMajority.Witness.OnBytes.Take
import MoulinMajority.Witness.PackedOnBytes.ReachZMachine
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.R5
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Witness MoulinMajority.ByteMove.Wit

def triSeed (j : Sit) : Dig := fun _ => ⟨j.val, by have := j.2; simp only [Tri, five5] at this; omega⟩
def triPk (j : Sit) : Bytes := (kit.K.gen (triSeed j)).1

theorem tri_keys : Keys triPk := by
  refine ⟨fun i j h => ?_, fun j => ?_⟩
  · have := congrArg (·[0]?) h
    have hi : 0 < (List.ofFn (triSeed i)).length := by simp
    have hj : 0 < (List.ofFn (triSeed j)).length := by simp
    simp only [triPk, kit, plainKem, List.getElem?_append_left hi, List.getElem?_append_left hj, List.getElem?_ofFn] at this
    simp only [triSeed] at this
    exact Fin.ext (by simpa using this)
  · show (List.ofFn (triSeed j) ++ List.replicate 1504 0).length = 1568
    simp only [List.length_append, List.length_ofFn, List.length_replicate]

theorem machs_first (tab : Wit.Tab kit) : ∃ (pk : Sit → Bytes) (m : Below),
    (pk, ({ pk := pk }, m.1), m.2) ∈ (fixed tab (Hop.raise ((Wit.Γ kit).first ()))).support ∧ Keys pk ∧ m.1.2 = .init ∧
    m.2.1 = { pk := pk } ∧ m.2.2 = (triSeed, []) :=
  ⟨triPk, (((), GameState.init), ({ pk := triPk } : Safe Tri), (triSeed, [])), first_mem kit tab triSeed, tri_keys, rfl, rfl, rfl⟩
end MoulinMajority.ByteMove.PkWit.R5
