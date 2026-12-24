import Problems.Laws
import Fips.Keys
import Ring.Real
import Basic.Dependent
set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace Problems
open Lean.Grind FinSum Modular

abbrev Bytes := List Nat

def tab {α : Type} (n : Nat) (g : Nat → α) : List α := (List.range n).map g

abbrev Rho := Fin (2 ^ 256)
/-- ρ and t. The key hash is ideal, so it stands for them. -/
structure Key where
  ρ : Rho
  t : List Fq

/-- Uniform on a finite type. -/
noncomputable def unifT (α : Type) [FinT α] : Skel.Dist α := Skel.Dist.unif (univ α)

end Problems
