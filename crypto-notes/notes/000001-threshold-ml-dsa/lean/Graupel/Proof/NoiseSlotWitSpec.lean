import Graupel.Statement.Circuit.Program
noncomputable section
namespace Graupel.Proof.Noise.Slots.Wit
open Classical Finset Function Graupel.Proof.Rows
open Graupel (maskSpot)

def Solved : Prop := ∀ C α, let P := program C α
  let O := [outputs.x 0, outputs.x 1, outputs.holder] ++ List.ofFn outputs.u ++ List.ofFn outputs.heads
  P.length = 5654 ∧ (∀ i : Fin P.length, ∀ j ∈ P[i].inputs, j < i) ∧ O.Nodup ∧ (∀ i ∈ O, i < P.length) ∧
    ∀ w s, ∃ vs, Clear P w s vs

end Graupel.Proof.Noise.Slots.Wit
