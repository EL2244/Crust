import Digest.Proof.Plant
/-! # Adding a constant to the matrix of a stream can be undone -/
namespace Aggregate
open Digest

theorem plant_back {x : Stream} {G : KeyMatrix} (h : matrixOf x = some G) (G' : KeyMatrix) :
    plant (plant x G') G = x := by
  have := congrArg Prod.fst (exchange_involutive (x, G'))
  simpa only [exchange, h, Option.getD_some] using this

theorem add_back (c : KeyMatrix) (x : Stream) :
    let add (c : KeyMatrix) (x : Stream) := (matrixOf x).elim x fun G => plant x (G + c)
    add (-c) (add c x) = x := by
  intro add
  cases h : matrixOf x with
  | none => simp only [add, h, Option.elim_none]
  | some G =>
    simp only [add, h, Option.elim_some, matrixOf_plant, Option.map_some, add_neg_cancel_right]
    exact plant_back h _

end Aggregate
