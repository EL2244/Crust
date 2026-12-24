import Sylvanite.Spec.Lemmas.Math.Quantum.Window
/-! Independent runs of one program, collected in a list. -/
open ENNReal
namespace Sylvanite
open Sylvanite.Comp hiding pure
variable {Q β : Type} {R : Q → Type}
/-- The given number of runs of `mk`, with their results listed in order. -/
def iter (mk : Comp Q R β) : ℕ → Comp Q R (List β)
  | 0 => pure []
  | n + 1 => do let ks ← iter mk n; let k ← mk; pure (ks ++ [k])

end Sylvanite
