import Problems.Filter.Filter
set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace Problems.PF
open Lean.Grind FinSum Modular Classical Skel Skel.Dist
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT unifNat

theorem dec_irrel (p : Prop) (a b : Decidable p) : @decide p a = @decide p b := by rw [Subsingleton.elim a b]

end Problems.PF
