import Prob.ROM
set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace Skel
open Dist Prog

theorem lsum_filter {ι : Type} (u : List ι) (p : ι → Bool) (f : ι → Rat) :
    lsum (u.filter p) f = lsum u (fun x => if p x then f x else 0) := by
  induction u with
  | nil => rfl
  | cons x u ih => cases h : p x <;> simp [h, ih]

end Skel
