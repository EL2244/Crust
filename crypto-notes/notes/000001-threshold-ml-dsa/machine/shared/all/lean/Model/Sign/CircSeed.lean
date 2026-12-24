import Model.Sign.CircKeygen
set_option linter.unusedSectionVars false
namespace Sig.Circ
open Lean.Grind

/-- specs/moulin-signing.md, section 3.3: ρ = (∑_{i<10} sd_i P^i) mod 2^256. -/
def seedRho (sd : Nat → Nat) : Nat := sumTo 10 (fun i => sd i * 𝐏ₙ ^ i) % 2 ^ 256

end Sig.Circ
