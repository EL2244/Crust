import Problems.Defs
import Prob.Literal
set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace Problems
open FinSum Modular Classical Skel

/-- The environment with A planted at ρ. -/
def Env.plant (E : Env) (ρ : Rho) (A : Mat) : Env := ⟨upd E.xa ρ A, E.sb⟩
end Problems
