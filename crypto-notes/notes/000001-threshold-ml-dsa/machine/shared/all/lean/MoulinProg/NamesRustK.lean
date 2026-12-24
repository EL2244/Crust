import MoulinProg.ShipCalls
import Lang.RNamesC
/-! A test of all entries of a list, in two halves. -/
namespace Threshold.MoulinProg
open Threshold.Lang Threshold.Lang.Kit
theorem halves {α : Type} {l : List α} {f : α → Bool} (h0 : (part 2 l 0).all f = true) (h1 : (part 2 l 1).all f = true) : l.all f = true :=
  List.all_eq_true.2 fun x hx => by
    obtain ⟨k, hk, m⟩ := mem_part (n := 2) (by decide) hx
    match k, hk with
    | 0, _ => exact List.all_eq_true.1 h0 x m
    | 1, _ => exact List.all_eq_true.1 h1 x m
end Threshold.MoulinProg
