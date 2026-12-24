import NistP.Small.RoutineA64.Sound
import NistP.Small.A64.Numbers384
import NistP.Small.A64.Numbers521
/-! # REDUCE modulo p -/
namespace NistP.Small.A64.Routed
open Isa NistP.Small.Inv

theorem reduces521 [Routines] {X : Format NistP.P521.p} {R F rest} (G : A64.Gives F (head521 ++ rest)) : Means X (ideal NistP.P521 R) (F.fn (baseOf "reduceP")) 9 (one "reduce" [.const params521.p, .data 0 (nine 0)] 9) :=
  reduce_means (reduceP521 G) fun x => by rw [G _ f521.reduceP rfl, G _ f521.reduceP rfl]; exact Inv.eval_cut f521.reduceP x
theorem reduces384 [Routines] {X : Format NistP.P384.p} {R F rest} (G : A64.Gives F (head384 ++ rest)) : Means X (ideal NistP.P384 R) (F.fn (baseOf "reduceP")) 9 (one "reduce" [.const params384.p, .data 0 (nine 0)] 9) :=
  reduce_means (reduceP384 G) fun x => by rw [G _ f384.reduceP rfl, G _ f384.reduceP rfl]; exact Inv.eval_cut f384.reduceP x

end NistP.Small.A64.Routed
